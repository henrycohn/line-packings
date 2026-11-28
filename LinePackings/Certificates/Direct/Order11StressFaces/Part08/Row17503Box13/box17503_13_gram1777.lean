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
private theorem box17503_13_gram1777_run : box17503_13_gram1755_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1755_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1755_right

private def box17503_13_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_right 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1777_left : Option (Grid 11) := box17503_13_gram1777_leftRows.map Grid.ofRows
private theorem box17503_13_gram1777_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_right 0 0 1 10 (113591201807175) false = box17503_13_gram1777_left := by decide +kernel

private def box17503_13_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_right 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1777_right : Option (Grid 11) := box17503_13_gram1777_rightRows.map Grid.ofRows
private theorem box17503_13_gram1777_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_right 0 0 1 10 (113591201807175) true = box17503_13_gram1777_right := by decide +kernel

private def box17503_13_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1777_left.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8))).map Grid.toRows)
private def box17503_13_gram1778_run0 : Option (Grid 11) := box17503_13_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1778_run0_eq : (box17503_13_gram1777_left.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8)) = box17503_13_gram1778_run0 := by decide +kernel

private theorem box17503_13_gram1778_run : box17503_13_gram1777_left.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8) = box17503_13_gram1778_run0 :=
  box17503_13_gram1778_run0_eq

private def box17503_13_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1778_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1778_left : Option (Grid 11) := box17503_13_gram1778_leftRows.map Grid.ofRows
private theorem box17503_13_gram1778_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1778_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1778_left := by decide +kernel

private def box17503_13_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1778_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1778_right : Option (Grid 11) := box17503_13_gram1778_rightRows.map Grid.ofRows
private theorem box17503_13_gram1778_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1778_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1778_right := by decide +kernel

private def box17503_13_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1778_left.bind (run row17503Orientation.signs 8 0x918393a8a94191839781938171a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1779_run0 : Option (Grid 11) := box17503_13_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1779_run0_eq : (box17503_13_gram1778_left.bind (run row17503Orientation.signs 8 0x918393a8a94191839781938171a8a0879184918387a184a1a3819381a0818031)) = box17503_13_gram1779_run0 := by decide +kernel

private def box17503_13_gram1779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1779_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191839781938171a8a087))).map Grid.toRows)
private def box17503_13_gram1779_run8 : Option (Grid 11) := box17503_13_gram1779_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1779_run8_eq : (box17503_13_gram1779_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191839781938171a8a087)) = box17503_13_gram1779_run8 := by decide +kernel

private theorem box17503_13_gram1779_run : box17503_13_gram1778_left.bind (run row17503Orientation.signs 16 0x918393a8a94191839781938171a8a0879184918387a184a1a3819381a0818031) = box17503_13_gram1779_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a94191839781938171a8a0879184918387a184a1a3819381a0818031 box17503_13_gram1779_run0_eq (box17503_13_gram1779_run8_eq)

private def box17503_13_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1779_run8 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1779_left : Option (Grid 11) := box17503_13_gram1779_leftRows.map Grid.ofRows
private theorem box17503_13_gram1779_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1779_run8 0 0 8 10 (-33135461834859) false = box17503_13_gram1779_left := by decide +kernel

private def box17503_13_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1779_run8 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1779_right : Option (Grid 11) := box17503_13_gram1779_rightRows.map Grid.ofRows
private theorem box17503_13_gram1779_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1779_run8 0 0 8 10 (-33135461834859) true = box17503_13_gram1779_right := by decide +kernel

private def box17503_13_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1779_left.bind (run row17503Orientation.signs 8 0x9432425193212130321021a94298927682a554a192a14381a2517251a941215097a875a851a850a8918484a1a941))).map Grid.toRows)
private def box17503_13_gram1780_run0 : Option (Grid 11) := box17503_13_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1780_run0_eq : (box17503_13_gram1779_left.bind (run row17503Orientation.signs 8 0x9432425193212130321021a94298927682a554a192a14381a2517251a941215097a875a851a850a8918484a1a941)) = box17503_13_gram1780_run0 := by decide +kernel

private def box17503_13_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1780_run0.bind (run row17503Orientation.signs 8 0x9432425193212130321021a94298927682a554a192a14381a2517251a941))).map Grid.toRows)
private def box17503_13_gram1780_run8 : Option (Grid 11) := box17503_13_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1780_run8_eq : (box17503_13_gram1780_run0.bind (run row17503Orientation.signs 8 0x9432425193212130321021a94298927682a554a192a14381a2517251a941)) = box17503_13_gram1780_run8 := by decide +kernel

private def box17503_13_gram1780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1780_run8.bind (run row17503Orientation.signs 7 0x9432425193212130321021a94298))).map Grid.toRows)
private def box17503_13_gram1780_run16 : Option (Grid 11) := box17503_13_gram1780_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1780_run16_eq : (box17503_13_gram1780_run8.bind (run row17503Orientation.signs 7 0x9432425193212130321021a94298)) = box17503_13_gram1780_run16 := by decide +kernel

private theorem box17503_13_gram1780_run : box17503_13_gram1779_left.bind (run row17503Orientation.signs 23 0x9432425193212130321021a94298927682a554a192a14381a2517251a941215097a875a851a850a8918484a1a941) = box17503_13_gram1780_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9432425193212130321021a94298927682a554a192a14381a2517251a941215097a875a851a850a8918484a1a941 box17503_13_gram1780_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9432425193212130321021a94298927682a554a192a14381a2517251a941 box17503_13_gram1780_run8_eq (box17503_13_gram1780_run16_eq))

def box17503_13_gram1780 : Tree 11 := .close 23 0x9432425193212130321021a94298927682a554a192a14381a2517251a941215097a875a851a850a8918484a1a941
private theorem box17503_13_gram1780_checked : box17503_13_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1779_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1780_run (by decide +kernel)

private def box17503_13_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1779_right.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8a087a285918487a184a140a1a081a941))).map Grid.toRows)
private def box17503_13_gram1781_run0 : Option (Grid 11) := box17503_13_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1781_run0_eq : (box17503_13_gram1779_right.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8a087a285918487a184a140a1a081a941)) = box17503_13_gram1781_run0 := by decide +kernel

private def box17503_13_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1781_run0.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8))).map Grid.toRows)
private def box17503_13_gram1781_run8 : Option (Grid 11) := box17503_13_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1781_run8_eq : (box17503_13_gram1781_run0.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8)) = box17503_13_gram1781_run8 := by decide +kernel

private def box17503_13_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1781_run8.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a02150))).map Grid.toRows)
private def box17503_13_gram1781_run16 : Option (Grid 11) := box17503_13_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1781_run16_eq : (box17503_13_gram1781_run8.bind (run row17503Orientation.signs 8 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a02150)) = box17503_13_gram1781_run16 := by decide +kernel

private def box17503_13_gram1781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1781_run16.bind (run row17503Orientation.signs 8 0x9251923195212130321021a9927691849543))).map Grid.toRows)
private def box17503_13_gram1781_run24 : Option (Grid 11) := box17503_13_gram1781_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1781_run24_eq : (box17503_13_gram1781_run16.bind (run row17503Orientation.signs 8 0x9251923195212130321021a9927691849543)) = box17503_13_gram1781_run24 := by decide +kernel

private def box17503_13_gram1781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1781_run24.bind (run row17503Orientation.signs 1 0x9251))).map Grid.toRows)
private def box17503_13_gram1781_run32 : Option (Grid 11) := box17503_13_gram1781_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1781_run32_eq : (box17503_13_gram1781_run24.bind (run row17503Orientation.signs 1 0x9251)) = box17503_13_gram1781_run32 := by decide +kernel

private theorem box17503_13_gram1781_run : box17503_13_gram1779_right.bind (run row17503Orientation.signs 33 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8a087a285918487a184a140a1a081a941) = box17503_13_gram1781_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8a087a285918487a184a140a1a081a941 box17503_13_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8 box17503_13_gram1781_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a02150 box17503_13_gram1781_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9251923195212130321021a9927691849543 box17503_13_gram1781_run24_eq (box17503_13_gram1781_run32_eq))))

def box17503_13_gram1781 : Tree 11 := .close 33 0x9251923195212130321021a992769184954354a192a14381a2517251a94184a0215097a895a875a893a853a871a851a850a8a087a285918487a184a140a1a081a941
private theorem box17503_13_gram1781_checked : box17503_13_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1779_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1781_run (by decide +kernel)

def box17503_13_gram1779 : Tree 11 := .split 16 0x918393a8a94191839781938171a8a0879184918387a184a1a3819381a0818031 8 10 (-33135461834859) box17503_13_gram1780 box17503_13_gram1781
private theorem box17503_13_gram1779_checked : box17503_13_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1778_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1779_run box17503_13_gram1779_left_eq box17503_13_gram1779_right_eq box17503_13_gram1780_checked box17503_13_gram1781_checked

private def box17503_13_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1778_right.bind (run row17503Orientation.signs 6 0x93819184918384a193818031))).map Grid.toRows)
private def box17503_13_gram1782_run0 : Option (Grid 11) := box17503_13_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1782_run0_eq : (box17503_13_gram1778_right.bind (run row17503Orientation.signs 6 0x93819184918384a193818031)) = box17503_13_gram1782_run0 := by decide +kernel

private theorem box17503_13_gram1782_run : box17503_13_gram1778_right.bind (run row17503Orientation.signs 6 0x93819184918384a193818031) = box17503_13_gram1782_run0 :=
  box17503_13_gram1782_run0_eq

private def box17503_13_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1782_run0 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1782_left : Option (Grid 11) := box17503_13_gram1782_leftRows.map Grid.ofRows
private theorem box17503_13_gram1782_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1782_run0 0 0 8 10 (-33135461834859) false = box17503_13_gram1782_left := by decide +kernel

private def box17503_13_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1782_run0 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1782_right : Option (Grid 11) := box17503_13_gram1782_rightRows.map Grid.ofRows
private theorem box17503_13_gram1782_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1782_run0 0 0 8 10 (-33135461834859) true = box17503_13_gram1782_right := by decide +kernel

private def box17503_13_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1782_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94175a851a89184918384a1a381))).map Grid.toRows)
private def box17503_13_gram1783_run0 : Option (Grid 11) := box17503_13_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1783_run0_eq : (box17503_13_gram1782_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94175a851a89184918384a1a381)) = box17503_13_gram1783_run0 := by decide +kernel

private def box17503_13_gram1783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1783_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_13_gram1783_run8 : Option (Grid 11) := box17503_13_gram1783_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1783_run8_eq : (box17503_13_gram1783_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_13_gram1783_run8 := by decide +kernel

private theorem box17503_13_gram1783_run : box17503_13_gram1782_left.bind (run row17503Orientation.signs 12 0x918393a8a941918393a8a94175a851a89184918384a1a381) = box17503_13_gram1783_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393a8a941918393a8a94175a851a89184918384a1a381 box17503_13_gram1783_run0_eq (box17503_13_gram1783_run8_eq)

private def box17503_13_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1783_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1783_left : Option (Grid 11) := box17503_13_gram1783_leftRows.map Grid.ofRows
private theorem box17503_13_gram1783_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1783_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1783_left := by decide +kernel

private def box17503_13_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1783_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1783_right : Option (Grid 11) := box17503_13_gram1783_rightRows.map Grid.ofRows
private theorem box17503_13_gram1783_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1783_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1783_right := by decide +kernel

private def box17503_13_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1783_left.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a871a851a850a8918487a175a184a1a081a941))).map Grid.toRows)
private def box17503_13_gram1784_run0 : Option (Grid 11) := box17503_13_gram1784_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1784_run0_eq : (box17503_13_gram1783_left.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a871a851a850a8918487a175a184a1a081a941)) = box17503_13_gram1784_run0 := by decide +kernel

private def box17503_13_gram1784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1784_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a871a8))).map Grid.toRows)
private def box17503_13_gram1784_run8 : Option (Grid 11) := box17503_13_gram1784_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1784_run8_eq : (box17503_13_gram1784_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a871a8)) = box17503_13_gram1784_run8 := by decide +kernel

private def box17503_13_gram1784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1784_run8.bind (run row17503Orientation.signs 3 0xa29882a77296))).map Grid.toRows)
private def box17503_13_gram1784_run16 : Option (Grid 11) := box17503_13_gram1784_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1784_run16_eq : (box17503_13_gram1784_run8.bind (run row17503Orientation.signs 3 0xa29882a77296)) = box17503_13_gram1784_run16 := by decide +kernel

private theorem box17503_13_gram1784_run : box17503_13_gram1783_left.bind (run row17503Orientation.signs 19 0xa29882a77296927692a1a2517251a941215097a871a851a850a8918487a175a184a1a081a941) = box17503_13_gram1784_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa29882a77296927692a1a2517251a941215097a871a851a850a8918487a175a184a1a081a941 box17503_13_gram1784_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa29882a77296927692a1a2517251a941215097a871a8 box17503_13_gram1784_run8_eq (box17503_13_gram1784_run16_eq))

def box17503_13_gram1784 : Tree 11 := .close 19 0xa29882a77296927692a1a2517251a941215097a871a851a850a8918487a175a184a1a081a941
private theorem box17503_13_gram1784_checked : box17503_13_gram1784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1783_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1784_run (by decide +kernel)

private def box17503_13_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1783_right.bind (run row17503Orientation.signs 8 0x512021a9a298927692a1a2517251a94182a0215097a851a850a8918484a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1785_run0 : Option (Grid 11) := box17503_13_gram1785_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1785_run0_eq : (box17503_13_gram1783_right.bind (run row17503Orientation.signs 8 0x512021a9a298927692a1a2517251a94182a0215097a851a850a8918484a1a081a251a941)) = box17503_13_gram1785_run0 := by decide +kernel

private def box17503_13_gram1785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1785_run0.bind (run row17503Orientation.signs 8 0x512021a9a298927692a1a2517251a94182a02150))).map Grid.toRows)
private def box17503_13_gram1785_run8 : Option (Grid 11) := box17503_13_gram1785_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1785_run8_eq : (box17503_13_gram1785_run0.bind (run row17503Orientation.signs 8 0x512021a9a298927692a1a2517251a94182a02150)) = box17503_13_gram1785_run8 := by decide +kernel

private def box17503_13_gram1785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1785_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_13_gram1785_run16 : Option (Grid 11) := box17503_13_gram1785_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1785_run16_eq : (box17503_13_gram1785_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_13_gram1785_run16 := by decide +kernel

private theorem box17503_13_gram1785_run : box17503_13_gram1783_right.bind (run row17503Orientation.signs 18 0x512021a9a298927692a1a2517251a94182a0215097a851a850a8918484a1a081a251a941) = box17503_13_gram1785_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a9a298927692a1a2517251a94182a0215097a851a850a8918484a1a081a251a941 box17503_13_gram1785_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a9a298927692a1a2517251a94182a02150 box17503_13_gram1785_run8_eq (box17503_13_gram1785_run16_eq))

def box17503_13_gram1785 : Tree 11 := .close 18 0x512021a9a298927692a1a2517251a94182a0215097a851a850a8918484a1a081a251a941
private theorem box17503_13_gram1785_checked : box17503_13_gram1785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1783_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1785_run (by decide +kernel)

def box17503_13_gram1783 : Tree 11 := .split 12 0x918393a8a941918393a8a94175a851a89184918384a1a381 1 10 (107402298732381) box17503_13_gram1784 box17503_13_gram1785
private theorem box17503_13_gram1783_checked : box17503_13_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1782_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1783_run box17503_13_gram1783_left_eq box17503_13_gram1783_right_eq box17503_13_gram1784_checked box17503_13_gram1785_checked

private def box17503_13_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1782_right.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a94175a851a870a89184918387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1786_run0 : Option (Grid 11) := box17503_13_gram1786_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1786_run0_eq : (box17503_13_gram1782_right.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a94175a851a870a89184918387a184a1a381a081)) = box17503_13_gram1786_run0 := by decide +kernel

private def box17503_13_gram1786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1786_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a94175a8))).map Grid.toRows)
private def box17503_13_gram1786_run8 : Option (Grid 11) := box17503_13_gram1786_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1786_run8_eq : (box17503_13_gram1786_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a94175a8)) = box17503_13_gram1786_run8 := by decide +kernel

private def box17503_13_gram1786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1786_run8.bind (run row17503Orientation.signs 3 0x93a891a8a941))).map Grid.toRows)
private def box17503_13_gram1786_run16 : Option (Grid 11) := box17503_13_gram1786_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1786_run16_eq : (box17503_13_gram1786_run8.bind (run row17503Orientation.signs 3 0x93a891a8a941)) = box17503_13_gram1786_run16 := by decide +kernel

private theorem box17503_13_gram1786_run : box17503_13_gram1782_right.bind (run row17503Orientation.signs 19 0x93a891a8a941918393a891a8a941918393a8a94175a851a870a89184918387a184a1a381a081) = box17503_13_gram1786_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a891a8a941918393a891a8a941918393a8a94175a851a870a89184918387a184a1a381a081 box17503_13_gram1786_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a891a8a941918393a891a8a941918393a8a94175a8 box17503_13_gram1786_run8_eq (box17503_13_gram1786_run16_eq))

private def box17503_13_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1786_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1786_left : Option (Grid 11) := box17503_13_gram1786_leftRows.map Grid.ofRows
private theorem box17503_13_gram1786_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1786_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1786_left := by decide +kernel

private def box17503_13_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1786_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1786_right : Option (Grid 11) := box17503_13_gram1786_rightRows.map Grid.ofRows
private theorem box17503_13_gram1786_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1786_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1786_right := by decide +kernel

private def box17503_13_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1786_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a84398a087918387a175a184a1a081a941))).map Grid.toRows)
private def box17503_13_gram1787_run0 : Option (Grid 11) := box17503_13_gram1787_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1787_run0_eq : (box17503_13_gram1786_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a84398a087918387a175a184a1a081a941)) = box17503_13_gram1787_run0 := by decide +kernel

private def box17503_13_gram1787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1787_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a8))).map Grid.toRows)
private def box17503_13_gram1787_run8 : Option (Grid 11) := box17503_13_gram1787_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1787_run8_eq : (box17503_13_gram1787_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a8)) = box17503_13_gram1787_run8 := by decide +kernel

private def box17503_13_gram1787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1787_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a251))).map Grid.toRows)
private def box17503_13_gram1787_run16 : Option (Grid 11) := box17503_13_gram1787_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1787_run16_eq : (box17503_13_gram1787_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a251)) = box17503_13_gram1787_run16 := by decide +kernel

private def box17503_13_gram1787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1787_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a9))).map Grid.toRows)
private def box17503_13_gram1787_run24 : Option (Grid 11) := box17503_13_gram1787_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1787_run24_eq : (box17503_13_gram1787_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2514251a94193212130321021a9)) = box17503_13_gram1787_run24 := by decide +kernel

private def box17503_13_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1787_run24.bind (run row17503Orientation.signs 3 0x934242a1a291))).map Grid.toRows)
private def box17503_13_gram1787_run32 : Option (Grid 11) := box17503_13_gram1787_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1787_run32_eq : (box17503_13_gram1787_run24.bind (run row17503Orientation.signs 3 0x934242a1a291)) = box17503_13_gram1787_run32 := by decide +kernel

private theorem box17503_13_gram1787_run : box17503_13_gram1786_left.bind (run row17503Orientation.signs 35 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a84398a087918387a175a184a1a081a941) = box17503_13_gram1787_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a84398a087918387a175a184a1a081a941 box17503_13_gram1787_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a8 box17503_13_gram1787_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a251 box17503_13_gram1787_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a1a2913291a2514251a94193212130321021a9 box17503_13_gram1787_run24_eq (box17503_13_gram1787_run32_eq))))

def box17503_13_gram1787 : Tree 11 := .close 35 0x934242a1a2913291a2514251a94193212130321021a991a8a2877296927654a192a14381a2517251a941215097a891a871a851a850a84398a087918387a175a184a1a081a941
private theorem box17503_13_gram1787_checked : box17503_13_gram1787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1786_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1787_run (by decide +kernel)

private def box17503_13_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1786_right.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a891a851a850a89183a381a081a9419031))).map Grid.toRows)
private def box17503_13_gram1788_run0 : Option (Grid 11) := box17503_13_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1788_run0_eq : (box17503_13_gram1786_right.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a891a851a850a89183a381a081a9419031)) = box17503_13_gram1788_run0 := by decide +kernel

private def box17503_13_gram1788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1788_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a8))).map Grid.toRows)
private def box17503_13_gram1788_run8 : Option (Grid 11) := box17503_13_gram1788_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1788_run8_eq : (box17503_13_gram1788_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a8)) = box17503_13_gram1788_run8 := by decide +kernel

private def box17503_13_gram1788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1788_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a287729692769183))).map Grid.toRows)
private def box17503_13_gram1788_run16 : Option (Grid 11) := box17503_13_gram1788_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1788_run16_eq : (box17503_13_gram1788_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a94195412130321021a991a890a8a287729692769183)) = box17503_13_gram1788_run16 := by decide +kernel

private def box17503_13_gram1788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1788_run16.bind (run row17503Orientation.signs 7 0x905292a1a271a251a94195412130))).map Grid.toRows)
private def box17503_13_gram1788_run24 : Option (Grid 11) := box17503_13_gram1788_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1788_run24_eq : (box17503_13_gram1788_run16.bind (run row17503Orientation.signs 7 0x905292a1a271a251a94195412130)) = box17503_13_gram1788_run24 := by decide +kernel

private theorem box17503_13_gram1788_run : box17503_13_gram1786_right.bind (run row17503Orientation.signs 31 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a891a851a850a89183a381a081a9419031) = box17503_13_gram1788_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a891a851a850a89183a381a081a9419031 box17503_13_gram1788_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a8 box17503_13_gram1788_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a271a251a94195412130321021a991a890a8a287729692769183 box17503_13_gram1788_run16_eq (box17503_13_gram1788_run24_eq)))

def box17503_13_gram1788 : Tree 11 := .close 31 0x905292a1a271a251a94195412130321021a991a890a8a28772969276918354a192a1a2517251a941215097a893a891a851a850a89183a381a081a9419031
private theorem box17503_13_gram1788_checked : box17503_13_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1786_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1788_run (by decide +kernel)

def box17503_13_gram1786 : Tree 11 := .split 19 0x93a891a8a941918393a891a8a941918393a8a94175a851a870a89184918387a184a1a381a081 1 10 (107402298732381) box17503_13_gram1787 box17503_13_gram1788
private theorem box17503_13_gram1786_checked : box17503_13_gram1786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1782_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1786_run box17503_13_gram1786_left_eq box17503_13_gram1786_right_eq box17503_13_gram1787_checked box17503_13_gram1788_checked

def box17503_13_gram1782 : Tree 11 := .split 6 0x93819184918384a193818031 8 10 (-33135461834859) box17503_13_gram1783 box17503_13_gram1786
private theorem box17503_13_gram1782_checked : box17503_13_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1778_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1782_run box17503_13_gram1782_left_eq box17503_13_gram1782_right_eq box17503_13_gram1783_checked box17503_13_gram1786_checked

def box17503_13_gram1778 : Tree 11 := .split 5 0x918387a187a575a151a8 1 8 (188213684013902) box17503_13_gram1779 box17503_13_gram1782
private theorem box17503_13_gram1778_checked : box17503_13_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1777_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1778_run box17503_13_gram1778_left_eq box17503_13_gram1778_right_eq box17503_13_gram1779_checked box17503_13_gram1782_checked

private def box17503_13_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1777_right.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a151a851a4))).map Grid.toRows)
private def box17503_13_gram1789_run0 : Option (Grid 11) := box17503_13_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1789_run0_eq : (box17503_13_gram1777_right.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a151a851a4)) = box17503_13_gram1789_run0 := by decide +kernel

private theorem box17503_13_gram1789_run : box17503_13_gram1777_right.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a151a851a4) = box17503_13_gram1789_run0 :=
  box17503_13_gram1789_run0_eq

private def box17503_13_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1789_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1789_left : Option (Grid 11) := box17503_13_gram1789_leftRows.map Grid.ofRows
private theorem box17503_13_gram1789_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1789_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1789_left := by decide +kernel

private def box17503_13_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1789_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1789_right : Option (Grid 11) := box17503_13_gram1789_rightRows.map Grid.ofRows
private theorem box17503_13_gram1789_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1789_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1789_right := by decide +kernel

private def box17503_13_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1789_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190319184918387a184a1a3818031))).map Grid.toRows)
private def box17503_13_gram1790_run0 : Option (Grid 11) := box17503_13_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1790_run0_eq : (box17503_13_gram1789_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190319184918387a184a1a3818031)) = box17503_13_gram1790_run0 := by decide +kernel

private def box17503_13_gram1790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1790_run0.bind (run row17503Orientation.signs 7 0x918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_13_gram1790_run8 : Option (Grid 11) := box17503_13_gram1790_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1790_run8_eq : (box17503_13_gram1790_run0.bind (run row17503Orientation.signs 7 0x918393a8a941918393a8a9419183)) = box17503_13_gram1790_run8 := by decide +kernel

private theorem box17503_13_gram1790_run : box17503_13_gram1789_left.bind (run row17503Orientation.signs 15 0x918393a8a941918393a8a9419183938190319184918387a184a1a3818031) = box17503_13_gram1790_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x918393a8a941918393a8a9419183938190319184918387a184a1a3818031 box17503_13_gram1790_run0_eq (box17503_13_gram1790_run8_eq)

private def box17503_13_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1790_run8 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1790_left : Option (Grid 11) := box17503_13_gram1790_leftRows.map Grid.ofRows
private theorem box17503_13_gram1790_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1790_run8 0 0 8 10 (-33135461834859) false = box17503_13_gram1790_left := by decide +kernel

private def box17503_13_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1790_run8 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1790_right : Option (Grid 11) := box17503_13_gram1790_rightRows.map Grid.ofRows
private theorem box17503_13_gram1790_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1790_run8 0 0 8 10 (-33135461834859) true = box17503_13_gram1790_right := by decide +kernel

private def box17503_13_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1790_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a851a870a850a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1791_run0 : Option (Grid 11) := box17503_13_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run0_eq : (box17503_13_gram1790_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a851a870a850a8918484a1a381a081a941)) = box17503_13_gram1791_run0 := by decide +kernel

private def box17503_13_gram1791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a8))).map Grid.toRows)
private def box17503_13_gram1791_run8 : Option (Grid 11) := box17503_13_gram1791_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run8_eq : (box17503_13_gram1791_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a8)) = box17503_13_gram1791_run8 := by decide +kernel

private def box17503_13_gram1791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1))).map Grid.toRows)
private def box17503_13_gram1791_run16 : Option (Grid 11) := box17503_13_gram1791_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run16_eq : (box17503_13_gram1791_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1)) = box17503_13_gram1791_run16 := by decide +kernel

private def box17503_13_gram1791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a2859183))).map Grid.toRows)
private def box17503_13_gram1791_run24 : Option (Grid 11) := box17503_13_gram1791_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run24_eq : (box17503_13_gram1791_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a2859183)) = box17503_13_gram1791_run24 := by decide +kernel

private def box17503_13_gram1791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a2859285))).map Grid.toRows)
private def box17503_13_gram1791_run32 : Option (Grid 11) := box17503_13_gram1791_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run32_eq : (box17503_13_gram1791_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a2859285)) = box17503_13_gram1791_run32 := by decide +kernel

private def box17503_13_gram1791_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a28592859543))).map Grid.toRows)
private def box17503_13_gram1791_run40 : Option (Grid 11) := box17503_13_gram1791_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run40_eq : (box17503_13_gram1791_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a28592859543)) = box17503_13_gram1791_run40 := by decide +kernel

private def box17503_13_gram1791_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a271))).map Grid.toRows)
private def box17503_13_gram1791_run48 : Option (Grid 11) := box17503_13_gram1791_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run48_eq : (box17503_13_gram1791_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a271)) = box17503_13_gram1791_run48 := by decide +kernel

private def box17503_13_gram1791_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a0))).map Grid.toRows)
private def box17503_13_gram1791_run56 : Option (Grid 11) := box17503_13_gram1791_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run56_eq : (box17503_13_gram1791_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954397624381725182a0)) = box17503_13_gram1791_run56 := by decide +kernel

private def box17503_13_gram1791_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1791_run56.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_13_gram1791_run64 : Option (Grid 11) := box17503_13_gram1791_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1791_run64_eq : (box17503_13_gram1791_run56.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_13_gram1791_run64 := by decide +kernel

private theorem box17503_13_gram1791_run : box17503_13_gram1790_left.bind (run row17503Orientation.signs 69 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a851a870a850a8918484a1a381a081a941) = box17503_13_gram1791_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a851a870a850a8918484a1a381a081a941 box17503_13_gram1791_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a8 box17503_13_gram1791_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1 box17503_13_gram1791_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a2859183 box17503_13_gram1791_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a2859285 box17503_13_gram1791_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a28592859543 box17503_13_gram1791_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a271 box17503_13_gram1791_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285928597a491a4954397624381725182a0 box17503_13_gram1791_run56_eq (box17503_13_gram1791_run64_eq))))))))

def box17503_13_gram1791 : Tree 11 := .close 69 0x21a7219772969276a285928597a491a4954397624381725182a021a08490a9807296a28592859062a27182a097a890a872969276a285928595436072a94182a097a893a87296a285928591839543a94182a097a893a8a28591837251a94182a093a8918397a175a154a1978143814081a251a941215093a853a851a870a850a8918484a1a381a081a941
private theorem box17503_13_gram1791_checked : box17503_13_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1790_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1791_run (by decide +kernel)

private def box17503_13_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1790_right.bind (run row17503Orientation.signs 8 0x4251213032549183425193a854a14381a94195a875a853a851a8918487a184a1a381))).map Grid.toRows)
private def box17503_13_gram1792_run0 : Option (Grid 11) := box17503_13_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1792_run0_eq : (box17503_13_gram1790_right.bind (run row17503Orientation.signs 8 0x4251213032549183425193a854a14381a94195a875a853a851a8918487a184a1a381)) = box17503_13_gram1792_run0 := by decide +kernel

private def box17503_13_gram1792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1792_run0.bind (run row17503Orientation.signs 8 0x4251213032549183425193a854a14381a941))).map Grid.toRows)
private def box17503_13_gram1792_run8 : Option (Grid 11) := box17503_13_gram1792_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1792_run8_eq : (box17503_13_gram1792_run0.bind (run row17503Orientation.signs 8 0x4251213032549183425193a854a14381a941)) = box17503_13_gram1792_run8 := by decide +kernel

private def box17503_13_gram1792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1792_run8.bind (run row17503Orientation.signs 1 0x4251))).map Grid.toRows)
private def box17503_13_gram1792_run16 : Option (Grid 11) := box17503_13_gram1792_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1792_run16_eq : (box17503_13_gram1792_run8.bind (run row17503Orientation.signs 1 0x4251)) = box17503_13_gram1792_run16 := by decide +kernel

private theorem box17503_13_gram1792_run : box17503_13_gram1790_right.bind (run row17503Orientation.signs 17 0x4251213032549183425193a854a14381a94195a875a853a851a8918487a184a1a381) = box17503_13_gram1792_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4251213032549183425193a854a14381a94195a875a853a851a8918487a184a1a381 box17503_13_gram1792_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4251213032549183425193a854a14381a941 box17503_13_gram1792_run8_eq (box17503_13_gram1792_run16_eq))

private def box17503_13_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1792_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1792_left : Option (Grid 11) := box17503_13_gram1792_leftRows.map Grid.ofRows
private theorem box17503_13_gram1792_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1792_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1792_left := by decide +kernel

private def box17503_13_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1792_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1792_right : Option (Grid 11) := box17503_13_gram1792_rightRows.map Grid.ofRows
private theorem box17503_13_gram1792_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1792_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1792_right := by decide +kernel

private def box17503_13_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1792_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a89184325487a175a184a154a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1793_run0 : Option (Grid 11) := box17503_13_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1793_run0_eq : (box17503_13_gram1792_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a89184325487a175a184a154a1a381a081a251a941)) = box17503_13_gram1793_run0 := by decide +kernel

private def box17503_13_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1793_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a891843254))).map Grid.toRows)
private def box17503_13_gram1793_run8 : Option (Grid 11) := box17503_13_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1793_run8_eq : (box17503_13_gram1793_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a891843254)) = box17503_13_gram1793_run8 := by decide +kernel

private def box17503_13_gram1793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1793_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251))).map Grid.toRows)
private def box17503_13_gram1793_run16 : Option (Grid 11) := box17503_13_gram1793_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1793_run16_eq : (box17503_13_gram1793_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251)) = box17503_13_gram1793_run16 := by decide +kernel

private def box17503_13_gram1793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1793_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287))).map Grid.toRows)
private def box17503_13_gram1793_run24 : Option (Grid 11) := box17503_13_gram1793_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1793_run24_eq : (box17503_13_gram1793_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a287)) = box17503_13_gram1793_run24 := by decide +kernel

private def box17503_13_gram1793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1793_run24.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_13_gram1793_run32 : Option (Grid 11) := box17503_13_gram1793_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1793_run32_eq : (box17503_13_gram1793_run24.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_13_gram1793_run32 := by decide +kernel

private theorem box17503_13_gram1793_run : box17503_13_gram1792_left.bind (run row17503Orientation.signs 34 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a89184325487a175a184a154a1a381a081a251a941) = box17503_13_gram1793_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a89184325487a175a184a154a1a381a081a251a941 box17503_13_gram1793_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a891843254 box17503_13_gram1793_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251 box17503_13_gram1793_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a291a2512130321021a990a850a8a287 box17503_13_gram1793_run24_eq (box17503_13_gram1793_run32_eq))))

def box17503_13_gram1793 : Tree 11 := .close 34 0x905292a1a291a2512130321021a990a850a8a287729692769285954354a14381a2517251a94182a0213097a853a851a89184325487a175a184a154a1a381a081a251a941
private theorem box17503_13_gram1793_checked : box17503_13_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1792_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1793_run (by decide +kernel)

private def box17503_13_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1792_right.bind (run row17503Orientation.signs 8 0x4098809490529276954354a192a14381a2517251215097a893a853a851a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1794_run0 : Option (Grid 11) := box17503_13_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1794_run0_eq : (box17503_13_gram1792_right.bind (run row17503Orientation.signs 8 0x4098809490529276954354a192a14381a2517251215097a893a853a851a850a884a140a1a381a081a941)) = box17503_13_gram1794_run0 := by decide +kernel

private def box17503_13_gram1794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1794_run0.bind (run row17503Orientation.signs 8 0x4098809490529276954354a192a14381a2517251215097a893a8))).map Grid.toRows)
private def box17503_13_gram1794_run8 : Option (Grid 11) := box17503_13_gram1794_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1794_run8_eq : (box17503_13_gram1794_run0.bind (run row17503Orientation.signs 8 0x4098809490529276954354a192a14381a2517251215097a893a8)) = box17503_13_gram1794_run8 := by decide +kernel

private def box17503_13_gram1794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1794_run8.bind (run row17503Orientation.signs 5 0x40988094905292769543))).map Grid.toRows)
private def box17503_13_gram1794_run16 : Option (Grid 11) := box17503_13_gram1794_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1794_run16_eq : (box17503_13_gram1794_run8.bind (run row17503Orientation.signs 5 0x40988094905292769543)) = box17503_13_gram1794_run16 := by decide +kernel

private theorem box17503_13_gram1794_run : box17503_13_gram1792_right.bind (run row17503Orientation.signs 21 0x4098809490529276954354a192a14381a2517251215097a893a853a851a850a884a140a1a381a081a941) = box17503_13_gram1794_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4098809490529276954354a192a14381a2517251215097a893a853a851a850a884a140a1a381a081a941 box17503_13_gram1794_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4098809490529276954354a192a14381a2517251215097a893a8 box17503_13_gram1794_run8_eq (box17503_13_gram1794_run16_eq))

def box17503_13_gram1794 : Tree 11 := .close 21 0x4098809490529276954354a192a14381a2517251215097a893a853a851a850a884a140a1a381a081a941
private theorem box17503_13_gram1794_checked : box17503_13_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1792_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1794_run (by decide +kernel)

def box17503_13_gram1792 : Tree 11 := .split 17 0x4251213032549183425193a854a14381a94195a875a853a851a8918487a184a1a381 1 10 (119780104881968) box17503_13_gram1793 box17503_13_gram1794
private theorem box17503_13_gram1792_checked : box17503_13_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1790_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1792_run box17503_13_gram1792_left_eq box17503_13_gram1792_right_eq box17503_13_gram1793_checked box17503_13_gram1794_checked

def box17503_13_gram1790 : Tree 11 := .split 15 0x918393a8a941918393a8a9419183938190319184918387a184a1a3818031 8 10 (-33135461834859) box17503_13_gram1791 box17503_13_gram1792
private theorem box17503_13_gram1790_checked : box17503_13_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1789_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1790_run box17503_13_gram1790_left_eq box17503_13_gram1790_right_eq box17503_13_gram1791_checked box17503_13_gram1792_checked

private def box17503_13_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1789_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031))).map Grid.toRows)
private def box17503_13_gram1795_run0 : Option (Grid 11) := box17503_13_gram1795_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1795_run0_eq : (box17503_13_gram1789_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031)) = box17503_13_gram1795_run0 := by decide +kernel

private theorem box17503_13_gram1795_run : box17503_13_gram1789_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031) = box17503_13_gram1795_run0 :=
  box17503_13_gram1795_run0_eq

private def box17503_13_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1795_run0 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1795_left : Option (Grid 11) := box17503_13_gram1795_leftRows.map Grid.ofRows
private theorem box17503_13_gram1795_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1795_run0 0 0 8 10 (-33135461834859) false = box17503_13_gram1795_left := by decide +kernel

private def box17503_13_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1795_run0 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1795_right : Option (Grid 11) := box17503_13_gram1795_rightRows.map Grid.ofRows
private theorem box17503_13_gram1795_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1795_run0 0 0 8 10 (-33135461834859) true = box17503_13_gram1795_right := by decide +kernel

private def box17503_13_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1795_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a941215053a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1796_run0 : Option (Grid 11) := box17503_13_gram1796_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1796_run0_eq : (box17503_13_gram1795_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a941215053a851a850a89184918384a1a381a081)) = box17503_13_gram1796_run0 := by decide +kernel

private def box17503_13_gram1796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1796_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a9412150))).map Grid.toRows)
private def box17503_13_gram1796_run8 : Option (Grid 11) := box17503_13_gram1796_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1796_run8_eq : (box17503_13_gram1796_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a9412150)) = box17503_13_gram1796_run8 := by decide +kernel

private def box17503_13_gram1796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1796_run8.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_13_gram1796_run16 : Option (Grid 11) := box17503_13_gram1796_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1796_run16_eq : (box17503_13_gram1796_run8.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_13_gram1796_run16 := by decide +kernel

private theorem box17503_13_gram1796_run : box17503_13_gram1795_left.bind (run row17503Orientation.signs 19 0x918393a8a941918393a8a941918393a84381a941215053a851a850a89184918384a1a381a081) = box17503_13_gram1796_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x918393a8a941918393a8a941918393a84381a941215053a851a850a89184918384a1a381a081 box17503_13_gram1796_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x918393a8a941918393a8a941918393a84381a9412150 box17503_13_gram1796_run8_eq (box17503_13_gram1796_run16_eq))

private def box17503_13_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1796_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1796_left : Option (Grid 11) := box17503_13_gram1796_leftRows.map Grid.ofRows
private theorem box17503_13_gram1796_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1796_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1796_left := by decide +kernel

private def box17503_13_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1796_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1796_right : Option (Grid 11) := box17503_13_gram1796_rightRows.map Grid.ofRows
private theorem box17503_13_gram1796_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1796_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1796_right := by decide +kernel

private def box17503_13_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1796_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a184a154a192a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1797_run0 : Option (Grid 11) := box17503_13_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1797_run0_eq : (box17503_13_gram1796_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a184a154a192a140a1a381a081a251a941)) = box17503_13_gram1797_run0 := by decide +kernel

private def box17503_13_gram1797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1797_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a1))).map Grid.toRows)
private def box17503_13_gram1797_run8 : Option (Grid 11) := box17503_13_gram1797_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1797_run8_eq : (box17503_13_gram1797_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a1)) = box17503_13_gram1797_run8 := by decide +kernel

private def box17503_13_gram1797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1797_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a02150))).map Grid.toRows)
private def box17503_13_gram1797_run16 : Option (Grid 11) := box17503_13_gram1797_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1797_run16_eq : (box17503_13_gram1797_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a02150)) = box17503_13_gram1797_run16 := by decide +kernel

private def box17503_13_gram1797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1797_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a29840989276))).map Grid.toRows)
private def box17503_13_gram1797_run24 : Option (Grid 11) := box17503_13_gram1797_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1797_run24_eq : (box17503_13_gram1797_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a921918021409130421021a993a890a8a29840989276)) = box17503_13_gram1797_run24 := by decide +kernel

private def box17503_13_gram1797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1797_run24.bind (run row17503Orientation.signs 7 0x92a1a291a251a941a92191802140))).map Grid.toRows)
private def box17503_13_gram1797_run32 : Option (Grid 11) := box17503_13_gram1797_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1797_run32_eq : (box17503_13_gram1797_run24.bind (run row17503Orientation.signs 7 0x92a1a291a251a941a92191802140)) = box17503_13_gram1797_run32 := by decide +kernel

private theorem box17503_13_gram1797_run : box17503_13_gram1796_left.bind (run row17503Orientation.signs 39 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a184a154a192a140a1a381a081a251a941) = box17503_13_gram1797_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a184a154a192a140a1a381a081a251a941 box17503_13_gram1797_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a1 box17503_13_gram1797_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a02150 box17503_13_gram1797_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a291a251a941a921918021409130421021a993a890a8a29840989276 box17503_13_gram1797_run24_eq (box17503_13_gram1797_run32_eq))))

def box17503_13_gram1797 : Tree 11 := .close 39 0x92a1a291a251a941a921918021409130421021a993a890a8a2984098927692859052a25172514251a94182a0215097a895a851a850a89184954387a175a184a154a192a140a1a381a081a251a941
private theorem box17503_13_gram1797_checked : box17503_13_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1796_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1797_run (by decide +kernel)

private def box17503_13_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1796_right.bind (run row17503Orientation.signs 8 0xa8418490905292a195a890a850a8954354a140a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1798_run0 : Option (Grid 11) := box17503_13_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1798_run0_eq : (box17503_13_gram1796_right.bind (run row17503Orientation.signs 8 0xa8418490905292a195a890a850a8954354a140a1a081a251a941)) = box17503_13_gram1798_run0 := by decide +kernel

private def box17503_13_gram1798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1798_run0.bind (run row17503Orientation.signs 5 0xa8418490905292a195a8))).map Grid.toRows)
private def box17503_13_gram1798_run8 : Option (Grid 11) := box17503_13_gram1798_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1798_run8_eq : (box17503_13_gram1798_run0.bind (run row17503Orientation.signs 5 0xa8418490905292a195a8)) = box17503_13_gram1798_run8 := by decide +kernel

private theorem box17503_13_gram1798_run : box17503_13_gram1796_right.bind (run row17503Orientation.signs 13 0xa8418490905292a195a890a850a8954354a140a1a081a251a941) = box17503_13_gram1798_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa8418490905292a195a890a850a8954354a140a1a081a251a941 box17503_13_gram1798_run0_eq (box17503_13_gram1798_run8_eq)

def box17503_13_gram1798 : Tree 11 := .close 13 0xa8418490905292a195a890a850a8954354a140a1a081a251a941
private theorem box17503_13_gram1798_checked : box17503_13_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1796_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1798_run (by decide +kernel)

def box17503_13_gram1796 : Tree 11 := .split 19 0x918393a8a941918393a8a941918393a84381a941215053a851a850a89184918384a1a381a081 1 10 (119780104881968) box17503_13_gram1797 box17503_13_gram1798
private theorem box17503_13_gram1796_checked : box17503_13_gram1796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1795_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1796_run box17503_13_gram1796_left_eq box17503_13_gram1796_right_eq box17503_13_gram1797_checked box17503_13_gram1798_checked

private def box17503_13_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1795_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94195a851a89184918384a1a381))).map Grid.toRows)
private def box17503_13_gram1799_run0 : Option (Grid 11) := box17503_13_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1799_run0_eq : (box17503_13_gram1795_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94195a851a89184918384a1a381)) = box17503_13_gram1799_run0 := by decide +kernel

private def box17503_13_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1799_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_13_gram1799_run8 : Option (Grid 11) := box17503_13_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1799_run8_eq : (box17503_13_gram1799_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183)) = box17503_13_gram1799_run8 := by decide +kernel

private theorem box17503_13_gram1799_run : box17503_13_gram1795_right.bind (run row17503Orientation.signs 14 0x93a8a941918393a8a941918393a8a94195a851a89184918384a1a381) = box17503_13_gram1799_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a941918393a8a941918393a8a94195a851a89184918384a1a381 box17503_13_gram1799_run0_eq (box17503_13_gram1799_run8_eq)

private def box17503_13_gram1799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1799_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1799_left : Option (Grid 11) := box17503_13_gram1799_leftRows.map Grid.ofRows
private theorem box17503_13_gram1799_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1799_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1799_left := by decide +kernel

private def box17503_13_gram1799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1799_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1799_right : Option (Grid 11) := box17503_13_gram1799_rightRows.map Grid.ofRows
private theorem box17503_13_gram1799_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1799_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1799_right := by decide +kernel

private def box17503_13_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1799_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184918387a175a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1800_run0 : Option (Grid 11) := box17503_13_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1800_run0_eq : (box17503_13_gram1799_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184918387a175a184a140a1a381a081a941)) = box17503_13_gram1800_run0 := by decide +kernel

private def box17503_13_gram1800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1800_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184))).map Grid.toRows)
private def box17503_13_gram1800_run8 : Option (Grid 11) := box17503_13_gram1800_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1800_run8_eq : (box17503_13_gram1800_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184)) = box17503_13_gram1800_run8 := by decide +kernel

private def box17503_13_gram1800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1800_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251))).map Grid.toRows)
private def box17503_13_gram1800_run16 : Option (Grid 11) := box17503_13_gram1800_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1800_run16_eq : (box17503_13_gram1800_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251)) = box17503_13_gram1800_run16 := by decide +kernel

private def box17503_13_gram1800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1800_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a8))).map Grid.toRows)
private def box17503_13_gram1800_run24 : Option (Grid 11) := box17503_13_gram1800_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1800_run24_eq : (box17503_13_gram1800_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a941954193a891a890a8)) = box17503_13_gram1800_run24 := by decide +kernel

private def box17503_13_gram1800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1800_run24.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_13_gram1800_run32 : Option (Grid 11) := box17503_13_gram1800_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1800_run32_eq : (box17503_13_gram1800_run24.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_13_gram1800_run32 := by decide +kernel

private theorem box17503_13_gram1800_run : box17503_13_gram1799_left.bind (run row17503Orientation.signs 34 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184918387a175a184a140a1a381a081a941) = box17503_13_gram1800_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184918387a175a184a140a1a381a081a941 box17503_13_gram1800_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184 box17503_13_gram1800_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251 box17503_13_gram1800_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a271a941954193a891a890a8 box17503_13_gram1800_run24_eq (box17503_13_gram1800_run32_eq))))

def box17503_13_gram1800 : Tree 11 := .close 34 0x80944093905292a1a271a941954193a891a890a872969276918354a192a14381a2517251a941215097a893a851a850a843989184918387a175a184a140a1a381a081a941
private theorem box17503_13_gram1800_checked : box17503_13_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1799_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1800_run (by decide +kernel)

private def box17503_13_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1799_right.bind (run row17503Orientation.signs 8 0x843043104098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1801_run0 : Option (Grid 11) := box17503_13_gram1801_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1801_run0_eq : (box17503_13_gram1799_right.bind (run row17503Orientation.signs 8 0x843043104098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a381a081)) = box17503_13_gram1801_run0 := by decide +kernel

private def box17503_13_gram1801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1801_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a8954354a192a14381a251a941))).map Grid.toRows)
private def box17503_13_gram1801_run8 : Option (Grid 11) := box17503_13_gram1801_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1801_run8_eq : (box17503_13_gram1801_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a8954354a192a14381a251a941)) = box17503_13_gram1801_run8 := by decide +kernel

private def box17503_13_gram1801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1801_run8.bind (run row17503Orientation.signs 3 0x843043104098))).map Grid.toRows)
private def box17503_13_gram1801_run16 : Option (Grid 11) := box17503_13_gram1801_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1801_run16_eq : (box17503_13_gram1801_run8.bind (run row17503Orientation.signs 3 0x843043104098)) = box17503_13_gram1801_run16 := by decide +kernel

private theorem box17503_13_gram1801_run : box17503_13_gram1799_right.bind (run row17503Orientation.signs 19 0x843043104098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a381a081) = box17503_13_gram1801_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x843043104098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a381a081 box17503_13_gram1801_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x843043104098905295a8954354a192a14381a251a941 box17503_13_gram1801_run8_eq (box17503_13_gram1801_run16_eq))

def box17503_13_gram1801 : Tree 11 := .close 19 0x843043104098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a381a081
private theorem box17503_13_gram1801_checked : box17503_13_gram1801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1799_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1801_run (by decide +kernel)

def box17503_13_gram1799 : Tree 11 := .split 14 0x93a8a941918393a8a941918393a8a94195a851a89184918384a1a381 1 10 (119780104881968) box17503_13_gram1800 box17503_13_gram1801
private theorem box17503_13_gram1799_checked : box17503_13_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1795_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1799_run box17503_13_gram1799_left_eq box17503_13_gram1799_right_eq box17503_13_gram1800_checked box17503_13_gram1801_checked

def box17503_13_gram1795 : Tree 11 := .split 6 0x938190419184918384a18031 8 10 (-33135461834859) box17503_13_gram1796 box17503_13_gram1799
private theorem box17503_13_gram1795_checked : box17503_13_gram1795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1789_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1795_run box17503_13_gram1795_left_eq box17503_13_gram1795_right_eq box17503_13_gram1796_checked box17503_13_gram1799_checked

def box17503_13_gram1789 : Tree 11 := .split 7 0x74a1745187a575a154a151a851a4 1 8 (188213684013902) box17503_13_gram1790 box17503_13_gram1795
private theorem box17503_13_gram1789_checked : box17503_13_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1777_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1789_run box17503_13_gram1789_left_eq box17503_13_gram1789_right_eq box17503_13_gram1790_checked box17503_13_gram1795_checked

def box17503_13_gram1777 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1778 box17503_13_gram1789
theorem box17503_13_gram1777_checked : box17503_13_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1755_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1777_run box17503_13_gram1777_left_eq box17503_13_gram1777_right_eq box17503_13_gram1778_checked box17503_13_gram1789_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

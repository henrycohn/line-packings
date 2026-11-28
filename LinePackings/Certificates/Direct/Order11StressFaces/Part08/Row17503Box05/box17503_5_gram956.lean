module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram956_run : box17503_5_gram955_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram955_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram955_left

private def box17503_5_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram955_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram956_left : Option (Grid 11) := box17503_5_gram956_leftRows.map Grid.ofRows
private theorem box17503_5_gram956_left_eq : splitChild? row17503Orientation.signs box17503_5_gram955_left 0 0 1 8 (172069478299726) false = box17503_5_gram956_left := by decide +kernel

private def box17503_5_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram955_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram956_right : Option (Grid 11) := box17503_5_gram956_rightRows.map Grid.ofRows
private theorem box17503_5_gram956_right_eq : splitChild? row17503Orientation.signs box17503_5_gram955_left 0 0 1 8 (172069478299726) true = box17503_5_gram956_right := by decide +kernel

private def box17503_5_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram956_left.bind (run row17503Orientation.signs 8 0x90319381438184a040a1a081a083a3818031))).map Grid.toRows)
private def box17503_5_gram957_run0 : Option (Grid 11) := box17503_5_gram957_run0Rows.map Grid.ofRows
private theorem box17503_5_gram957_run0_eq : (box17503_5_gram956_left.bind (run row17503Orientation.signs 8 0x90319381438184a040a1a081a083a3818031)) = box17503_5_gram957_run0 := by decide +kernel

private def box17503_5_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram957_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_5_gram957_run8 : Option (Grid 11) := box17503_5_gram957_run8Rows.map Grid.ofRows
private theorem box17503_5_gram957_run8_eq : (box17503_5_gram957_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_5_gram957_run8 := by decide +kernel

private theorem box17503_5_gram957_run : box17503_5_gram956_left.bind (run row17503Orientation.signs 9 0x90319381438184a040a1a081a083a3818031) = box17503_5_gram957_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90319381438184a040a1a081a083a3818031 box17503_5_gram957_run0_eq (box17503_5_gram957_run8_eq)

private def box17503_5_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram957_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram957_left : Option (Grid 11) := box17503_5_gram957_leftRows.map Grid.ofRows
private theorem box17503_5_gram957_left_eq : splitChild? row17503Orientation.signs box17503_5_gram957_run8 0 0 1 10 (132957403678015) false = box17503_5_gram957_left := by decide +kernel

private def box17503_5_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram957_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram957_right : Option (Grid 11) := box17503_5_gram957_rightRows.map Grid.ofRows
private theorem box17503_5_gram957_right_eq : splitChild? row17503Orientation.signs box17503_5_gram957_run8 0 0 1 10 (132957403678015) true = box17503_5_gram957_right := by decide +kernel

private def box17503_5_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram957_left.bind (run row17503Orientation.signs 8 0x93819183938182a09183a25151a8918484a1a081a371))).map Grid.toRows)
private def box17503_5_gram958_run0 : Option (Grid 11) := box17503_5_gram958_run0Rows.map Grid.ofRows
private theorem box17503_5_gram958_run0_eq : (box17503_5_gram957_left.bind (run row17503Orientation.signs 8 0x93819183938182a09183a25151a8918484a1a081a371)) = box17503_5_gram958_run0 := by decide +kernel

private def box17503_5_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram958_run0.bind (run row17503Orientation.signs 3 0x938191839381))).map Grid.toRows)
private def box17503_5_gram958_run8 : Option (Grid 11) := box17503_5_gram958_run8Rows.map Grid.ofRows
private theorem box17503_5_gram958_run8_eq : (box17503_5_gram958_run0.bind (run row17503Orientation.signs 3 0x938191839381)) = box17503_5_gram958_run8 := by decide +kernel

private theorem box17503_5_gram958_run : box17503_5_gram957_left.bind (run row17503Orientation.signs 11 0x93819183938182a09183a25151a8918484a1a081a371) = box17503_5_gram958_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93819183938182a09183a25151a8918484a1a081a371 box17503_5_gram958_run0_eq (box17503_5_gram958_run8_eq)

private def box17503_5_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram958_run8 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram958_left : Option (Grid 11) := box17503_5_gram958_leftRows.map Grid.ofRows
private theorem box17503_5_gram958_left_eq : splitChild? row17503Orientation.signs box17503_5_gram958_run8 0 0 8 10 (-30814170640722) false = box17503_5_gram958_left := by decide +kernel

private def box17503_5_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram958_run8 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram958_right : Option (Grid 11) := box17503_5_gram958_rightRows.map Grid.ofRows
private theorem box17503_5_gram958_right_eq : splitChild? row17503Orientation.signs box17503_5_gram958_run8 0 0 8 10 (-30814170640722) true = box17503_5_gram958_right := by decide +kernel

private def box17503_5_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram958_left.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a285954387a154a182a053a851a8a28587a3a381))).map Grid.toRows)
private def box17503_5_gram959_run0 : Option (Grid 11) := box17503_5_gram959_run0Rows.map Grid.ofRows
private theorem box17503_5_gram959_run0_eq : (box17503_5_gram958_left.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a285954387a154a182a053a851a8a28587a3a381)) = box17503_5_gram959_run0 := by decide +kernel

private def box17503_5_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram959_run0.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a2859543))).map Grid.toRows)
private def box17503_5_gram959_run8 : Option (Grid 11) := box17503_5_gram959_run8Rows.map Grid.ofRows
private theorem box17503_5_gram959_run8_eq : (box17503_5_gram959_run0.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a2859543)) = box17503_5_gram959_run8 := by decide +kernel

private def box17503_5_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram959_run8.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a28592857285))).map Grid.toRows)
private def box17503_5_gram959_run16 : Option (Grid 11) := box17503_5_gram959_run16Rows.map Grid.ofRows
private theorem box17503_5_gram959_run16_eq : (box17503_5_gram959_run8.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a28592857285)) = box17503_5_gram959_run16 := by decide +kernel

private def box17503_5_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram959_run16.bind (run row17503Orientation.signs 4 0x81434392934242a1))).map Grid.toRows)
private def box17503_5_gram959_run24 : Option (Grid 11) := box17503_5_gram959_run24Rows.map Grid.ofRows
private theorem box17503_5_gram959_run24_eq : (box17503_5_gram959_run16.bind (run row17503Orientation.signs 4 0x81434392934242a1)) = box17503_5_gram959_run24 := by decide +kernel

private theorem box17503_5_gram959_run : box17503_5_gram958_left.bind (run row17503Orientation.signs 28 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a285954387a154a182a053a851a8a28587a3a381) = box17503_5_gram959_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a285954387a154a182a053a851a8a28587a3a381 box17503_5_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a2859543 box17503_5_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x81434392934242a1923121a0324042989276a28592857285 box17503_5_gram959_run16_eq (box17503_5_gram959_run24_eq)))

def box17503_5_gram959 : Tree 11 := .close 28 0x81434392934242a1923121a0324042989276a2859285728540a19781425182a075a8a087a285954387a154a182a053a851a8a28587a3a381
private theorem box17503_5_gram959_checked : box17503_5_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram959_run (by decide +kernel)

private def box17503_5_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram958_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a19781a94182a071a8a08787a1a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram960_run0 : Option (Grid 11) := box17503_5_gram960_run0Rows.map Grid.ofRows
private theorem box17503_5_gram960_run0_eq : (box17503_5_gram958_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a19781a94182a071a8a08787a1a25151a887a384a1a381a081)) = box17503_5_gram960_run0 := by decide +kernel

private def box17503_5_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram960_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a19781a94182a071a8))).map Grid.toRows)
private def box17503_5_gram960_run8 : Option (Grid 11) := box17503_5_gram960_run8Rows.map Grid.ofRows
private theorem box17503_5_gram960_run8_eq : (box17503_5_gram960_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a19781a94182a071a8)) = box17503_5_gram960_run8 := by decide +kernel

private def box17503_5_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram960_run8.bind (run row17503Orientation.signs 5 0x93212130321021a99276))).map Grid.toRows)
private def box17503_5_gram960_run16 : Option (Grid 11) := box17503_5_gram960_run16Rows.map Grid.ofRows
private theorem box17503_5_gram960_run16_eq : (box17503_5_gram960_run8.bind (run row17503Orientation.signs 5 0x93212130321021a99276)) = box17503_5_gram960_run16 := by decide +kernel

private theorem box17503_5_gram960_run : box17503_5_gram958_right.bind (run row17503Orientation.signs 21 0x93212130321021a99276a2857285918475a19781a94182a071a8a08787a1a25151a887a384a1a381a081) = box17503_5_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93212130321021a99276a2857285918475a19781a94182a071a8a08787a1a25151a887a384a1a381a081 box17503_5_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021a99276a2857285918475a19781a94182a071a8 box17503_5_gram960_run8_eq (box17503_5_gram960_run16_eq))

def box17503_5_gram960 : Tree 11 := .close 21 0x93212130321021a99276a2857285918475a19781a94182a071a8a08787a1a25151a887a384a1a381a081
private theorem box17503_5_gram960_checked : box17503_5_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram958_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram960_run (by decide +kernel)

def box17503_5_gram958 : Tree 11 := .split 11 0x93819183938182a09183a25151a8918484a1a081a371 8 10 (-30814170640722) box17503_5_gram959 box17503_5_gram960
private theorem box17503_5_gram958_checked : box17503_5_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram957_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram958_run box17503_5_gram958_left_eq box17503_5_gram958_right_eq box17503_5_gram959_checked box17503_5_gram960_checked

private def box17503_5_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram957_right.bind (run row17503Orientation.signs 5 0x9183918484a1a371a041))).map Grid.toRows)
private def box17503_5_gram961_run0 : Option (Grid 11) := box17503_5_gram961_run0Rows.map Grid.ofRows
private theorem box17503_5_gram961_run0_eq : (box17503_5_gram957_right.bind (run row17503Orientation.signs 5 0x9183918484a1a371a041)) = box17503_5_gram961_run0 := by decide +kernel

private theorem box17503_5_gram961_run : box17503_5_gram957_right.bind (run row17503Orientation.signs 5 0x9183918484a1a371a041) = box17503_5_gram961_run0 :=
  box17503_5_gram961_run0_eq

private def box17503_5_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram961_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram961_left : Option (Grid 11) := box17503_5_gram961_leftRows.map Grid.ofRows
private theorem box17503_5_gram961_left_eq : splitChild? row17503Orientation.signs box17503_5_gram961_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram961_left := by decide +kernel

private def box17503_5_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram961_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram961_right : Option (Grid 11) := box17503_5_gram961_rightRows.map Grid.ofRows
private theorem box17503_5_gram961_right_eq : splitChild? row17503Orientation.signs box17503_5_gram961_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram961_right := by decide +kernel

private def box17503_5_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram961_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a8))).map Grid.toRows)
private def box17503_5_gram962_run0 : Option (Grid 11) := box17503_5_gram962_run0Rows.map Grid.ofRows
private theorem box17503_5_gram962_run0_eq : (box17503_5_gram961_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a8)) = box17503_5_gram962_run0 := by decide +kernel

private def box17503_5_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram962_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_5_gram962_run8 : Option (Grid 11) := box17503_5_gram962_run8Rows.map Grid.ofRows
private theorem box17503_5_gram962_run8_eq : (box17503_5_gram962_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0)) = box17503_5_gram962_run8 := by decide +kernel

private theorem box17503_5_gram962_run : box17503_5_gram961_left.bind (run row17503Orientation.signs 13 0x82a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a8) = box17503_5_gram962_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a8 box17503_5_gram962_run0_eq (box17503_5_gram962_run8_eq)

private def box17503_5_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram962_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram962_left : Option (Grid 11) := box17503_5_gram962_leftRows.map Grid.ofRows
private theorem box17503_5_gram962_left_eq : splitChild? row17503Orientation.signs box17503_5_gram962_run8 0 0 1 8 (159705755286427) false = box17503_5_gram962_left := by decide +kernel

private def box17503_5_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram962_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram962_right : Option (Grid 11) := box17503_5_gram962_rightRows.map Grid.ofRows
private theorem box17503_5_gram962_right_eq : splitChild? row17503Orientation.signs box17503_5_gram962_run8 0 0 1 8 (159705755286427) true = box17503_5_gram962_right := by decide +kernel

private def box17503_5_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram962_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram963_run0 : Option (Grid 11) := box17503_5_gram963_run0Rows.map Grid.ofRows
private theorem box17503_5_gram963_run0_eq : (box17503_5_gram962_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3954384a1a38193814381a08140818031)) = box17503_5_gram963_run0 := by decide +kernel

private def box17503_5_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram963_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3))).map Grid.toRows)
private def box17503_5_gram963_run8 : Option (Grid 11) := box17503_5_gram963_run8Rows.map Grid.ofRows
private theorem box17503_5_gram963_run8_eq : (box17503_5_gram963_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3)) = box17503_5_gram963_run8 := by decide +kernel

private def box17503_5_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram963_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a0))).map Grid.toRows)
private def box17503_5_gram963_run16 : Option (Grid 11) := box17503_5_gram963_run16Rows.map Grid.ofRows
private theorem box17503_5_gram963_run16_eq : (box17503_5_gram963_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543a982958274a154a19381725182a0)) = box17503_5_gram963_run16 := by decide +kernel

private def box17503_5_gram963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram963_run16.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_5_gram963_run24 : Option (Grid 11) := box17503_5_gram963_run24Rows.map Grid.ofRows
private theorem box17503_5_gram963_run24_eq : (box17503_5_gram963_run16.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_5_gram963_run24 := by decide +kernel

private theorem box17503_5_gram963_run : box17503_5_gram962_left.bind (run row17503Orientation.signs 27 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3954384a1a38193814381a08140818031) = box17503_5_gram963_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3954384a1a38193814381a08140818031 box17503_5_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3 box17503_5_gram963_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a49543a982958274a154a19381725182a0 box17503_5_gram963_run16_eq (box17503_5_gram963_run24_eq)))

def box17503_5_gram963 : Tree 11 := .close 27 0x9276928597a49543a982958274a154a19381725182a021a0743075a851a870a89285918487a3954384a1a38193814381a08140818031
private theorem box17503_5_gram963_checked : box17503_5_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram962_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram963_run (by decide +kernel)

private def box17503_5_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram962_right.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram964_run0 : Option (Grid 11) := box17503_5_gram964_run0Rows.map Grid.ofRows
private theorem box17503_5_gram964_run0_eq : (box17503_5_gram962_right.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031)) = box17503_5_gram964_run0 := by decide +kernel

private def box17503_5_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram964_run0.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285))).map Grid.toRows)
private def box17503_5_gram964_run8 : Option (Grid 11) := box17503_5_gram964_run8Rows.map Grid.ofRows
private theorem box17503_5_gram964_run8_eq : (box17503_5_gram964_run0.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285)) = box17503_5_gram964_run8 := by decide +kernel

private def box17503_5_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram964_run8.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a285928595439052))).map Grid.toRows)
private def box17503_5_gram964_run16 : Option (Grid 11) := box17503_5_gram964_run16Rows.map Grid.ofRows
private theorem box17503_5_gram964_run16_eq : (box17503_5_gram964_run8.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a285928595439052)) = box17503_5_gram964_run16 := by decide +kernel

private def box17503_5_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram964_run16.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_5_gram964_run24 : Option (Grid 11) := box17503_5_gram964_run24Rows.map Grid.ofRows
private theorem box17503_5_gram964_run24_eq : (box17503_5_gram964_run16.bind (run row17503Orientation.signs 1 0xa042)) = box17503_5_gram964_run24 := by decide +kernel

private theorem box17503_5_gram964_run : box17503_5_gram962_right.bind (run row17503Orientation.signs 25 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031) = box17503_5_gram964_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031 box17503_5_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285 box17503_5_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa04240a1a04142984098a285928595439052 box17503_5_gram964_run16_eq (box17503_5_gram964_run24_eq)))

def box17503_5_gram964 : Tree 11 := .close 25 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031
private theorem box17503_5_gram964_checked : box17503_5_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram964_run (by decide +kernel)

def box17503_5_gram962 : Tree 11 := .split 13 0x82a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a8 1 8 (159705755286427) box17503_5_gram963 box17503_5_gram964
private theorem box17503_5_gram962_checked : box17503_5_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram961_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram962_run box17503_5_gram962_left_eq box17503_5_gram962_right_eq box17503_5_gram963_checked box17503_5_gram964_checked

private def box17503_5_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram961_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a19381a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_5_gram965_run0 : Option (Grid 11) := box17503_5_gram965_run0Rows.map Grid.ofRows
private theorem box17503_5_gram965_run0_eq : (box17503_5_gram961_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a19381a25153a851a8918484a1a381a081)) = box17503_5_gram965_run0 := by decide +kernel

private def box17503_5_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram965_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a1))).map Grid.toRows)
private def box17503_5_gram965_run8 : Option (Grid 11) := box17503_5_gram965_run8Rows.map Grid.ofRows
private theorem box17503_5_gram965_run8_eq : (box17503_5_gram965_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a1)) = box17503_5_gram965_run8 := by decide +kernel

private def box17503_5_gram965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram965_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram965_run16 : Option (Grid 11) := box17503_5_gram965_run16Rows.map Grid.ofRows
private theorem box17503_5_gram965_run16_eq : (box17503_5_gram965_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a285)) = box17503_5_gram965_run16 := by decide +kernel

private def box17503_5_gram965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram965_run16.bind (run row17503Orientation.signs 2 0x93a8a285))).map Grid.toRows)
private def box17503_5_gram965_run24 : Option (Grid 11) := box17503_5_gram965_run24Rows.map Grid.ofRows
private theorem box17503_5_gram965_run24_eq : (box17503_5_gram965_run16.bind (run row17503Orientation.signs 2 0x93a8a285)) = box17503_5_gram965_run24 := by decide +kernel

private theorem box17503_5_gram965_run : box17503_5_gram961_right.bind (run row17503Orientation.signs 26 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a19381a25153a851a8918484a1a381a081) = box17503_5_gram965_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a19381a25153a851a8918484a1a381a081 box17503_5_gram965_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a1 box17503_5_gram965_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a285a94182a0a285918382a0a28582a0a285 box17503_5_gram965_run16_eq (box17503_5_gram965_run24_eq)))

private def box17503_5_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram965_run24 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram965_left : Option (Grid 11) := box17503_5_gram965_leftRows.map Grid.ofRows
private theorem box17503_5_gram965_left_eq : splitChild? row17503Orientation.signs box17503_5_gram965_run24 0 0 1 8 (159705755286427) false = box17503_5_gram965_left := by decide +kernel

private def box17503_5_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram965_run24 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram965_right : Option (Grid 11) := box17503_5_gram965_rightRows.map Grid.ofRows
private theorem box17503_5_gram965_right_eq : splitChild? row17503Orientation.signs box17503_5_gram965_run24 0 0 1 8 (159705755286427) true = box17503_5_gram965_right := by decide +kernel

private def box17503_5_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram965_left.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324093a850a84298a28592859184954384a1a3814381a0814081803182a0))).map Grid.toRows)
private def box17503_5_gram966_run0 : Option (Grid 11) := box17503_5_gram966_run0Rows.map Grid.ofRows
private theorem box17503_5_gram966_run0_eq : (box17503_5_gram965_left.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324093a850a84298a28592859184954384a1a3814381a0814081803182a0)) = box17503_5_gram966_run0 := by decide +kernel

private def box17503_5_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram966_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324093a850a84298a28592859184))).map Grid.toRows)
private def box17503_5_gram966_run8 : Option (Grid 11) := box17503_5_gram966_run8Rows.map Grid.ofRows
private theorem box17503_5_gram966_run8_eq : (box17503_5_gram966_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324093a850a84298a28592859184)) = box17503_5_gram966_run8 := by decide +kernel

private def box17503_5_gram966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram966_run8.bind (run row17503Orientation.signs 4 0x80949052923184a0))).map Grid.toRows)
private def box17503_5_gram966_run16 : Option (Grid 11) := box17503_5_gram966_run16Rows.map Grid.ofRows
private theorem box17503_5_gram966_run16_eq : (box17503_5_gram966_run8.bind (run row17503Orientation.signs 4 0x80949052923184a0)) = box17503_5_gram966_run16 := by decide +kernel

private theorem box17503_5_gram966_run : box17503_5_gram965_left.bind (run row17503Orientation.signs 20 0x80949052923184a021a0324093a850a84298a28592859184954384a1a3814381a0814081803182a0) = box17503_5_gram966_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80949052923184a021a0324093a850a84298a28592859184954384a1a3814381a0814081803182a0 box17503_5_gram966_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052923184a021a0324093a850a84298a28592859184 box17503_5_gram966_run8_eq (box17503_5_gram966_run16_eq))

def box17503_5_gram966 : Tree 11 := .close 20 0x80949052923184a021a0324093a850a84298a28592859184954384a1a3814381a0814081803182a0
private theorem box17503_5_gram966_checked : box17503_5_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram965_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram966_run (by decide +kernel)

private def box17503_5_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram965_right.bind (run row17503Orientation.signs 8 0x21a4429321a0324093a842989285a943954384a1a3814381a0814081803182a0))).map Grid.toRows)
private def box17503_5_gram967_run0 : Option (Grid 11) := box17503_5_gram967_run0Rows.map Grid.ofRows
private theorem box17503_5_gram967_run0_eq : (box17503_5_gram965_right.bind (run row17503Orientation.signs 8 0x21a4429321a0324093a842989285a943954384a1a3814381a0814081803182a0)) = box17503_5_gram967_run0 := by decide +kernel

private def box17503_5_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram967_run0.bind (run row17503Orientation.signs 8 0x21a4429321a0324093a842989285a943))).map Grid.toRows)
private def box17503_5_gram967_run8 : Option (Grid 11) := box17503_5_gram967_run8Rows.map Grid.ofRows
private theorem box17503_5_gram967_run8_eq : (box17503_5_gram967_run0.bind (run row17503Orientation.signs 8 0x21a4429321a0324093a842989285a943)) = box17503_5_gram967_run8 := by decide +kernel

private theorem box17503_5_gram967_run : box17503_5_gram965_right.bind (run row17503Orientation.signs 16 0x21a4429321a0324093a842989285a943954384a1a3814381a0814081803182a0) = box17503_5_gram967_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a4429321a0324093a842989285a943954384a1a3814381a0814081803182a0 box17503_5_gram967_run0_eq (box17503_5_gram967_run8_eq)

def box17503_5_gram967 : Tree 11 := .close 16 0x21a4429321a0324093a842989285a943954384a1a3814381a0814081803182a0
private theorem box17503_5_gram967_checked : box17503_5_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram965_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram967_run (by decide +kernel)

def box17503_5_gram965 : Tree 11 := .split 26 0x93a8a285a94182a0a285918382a0a28582a0a28582a093a8a2854251a94182a0918354a19381a25153a851a8918484a1a381a081 1 8 (159705755286427) box17503_5_gram966 box17503_5_gram967
private theorem box17503_5_gram965_checked : box17503_5_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram961_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram965_run box17503_5_gram965_left_eq box17503_5_gram965_right_eq box17503_5_gram966_checked box17503_5_gram967_checked

def box17503_5_gram961 : Tree 11 := .split 5 0x9183918484a1a371a041 8 10 (-30814170640722) box17503_5_gram962 box17503_5_gram965
private theorem box17503_5_gram961_checked : box17503_5_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram957_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram961_run box17503_5_gram961_left_eq box17503_5_gram961_right_eq box17503_5_gram962_checked box17503_5_gram965_checked

def box17503_5_gram957 : Tree 11 := .split 9 0x90319381438184a040a1a081a083a3818031 1 10 (132957403678015) box17503_5_gram958 box17503_5_gram961
private theorem box17503_5_gram957_checked : box17503_5_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram956_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram957_run box17503_5_gram957_left_eq box17503_5_gram957_right_eq box17503_5_gram958_checked box17503_5_gram961_checked

private def box17503_5_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram956_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431))).map Grid.toRows)
private def box17503_5_gram968_run0 : Option (Grid 11) := box17503_5_gram968_run0Rows.map Grid.ofRows
private theorem box17503_5_gram968_run0_eq : (box17503_5_gram956_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431)) = box17503_5_gram968_run0 := by decide +kernel

private theorem box17503_5_gram968_run : box17503_5_gram956_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431) = box17503_5_gram968_run0 :=
  box17503_5_gram968_run0_eq

private def box17503_5_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram968_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram968_left : Option (Grid 11) := box17503_5_gram968_leftRows.map Grid.ofRows
private theorem box17503_5_gram968_left_eq : splitChild? row17503Orientation.signs box17503_5_gram968_run0 0 0 1 10 (132957403678015) false = box17503_5_gram968_left := by decide +kernel

private def box17503_5_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram968_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram968_right : Option (Grid 11) := box17503_5_gram968_rightRows.map Grid.ofRows
private theorem box17503_5_gram968_right_eq : splitChild? row17503Orientation.signs box17503_5_gram968_run0 0 0 1 10 (132957403678015) true = box17503_5_gram968_right := by decide +kernel

private def box17503_5_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram968_left.bind (run row17503Orientation.signs 6 0x54a1a94151a8918393819031))).map Grid.toRows)
private def box17503_5_gram969_run0 : Option (Grid 11) := box17503_5_gram969_run0Rows.map Grid.ofRows
private theorem box17503_5_gram969_run0_eq : (box17503_5_gram968_left.bind (run row17503Orientation.signs 6 0x54a1a94151a8918393819031)) = box17503_5_gram969_run0 := by decide +kernel

private theorem box17503_5_gram969_run : box17503_5_gram968_left.bind (run row17503Orientation.signs 6 0x54a1a94151a8918393819031) = box17503_5_gram969_run0 :=
  box17503_5_gram969_run0_eq

private def box17503_5_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram969_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram969_left : Option (Grid 11) := box17503_5_gram969_leftRows.map Grid.ofRows
private theorem box17503_5_gram969_left_eq : splitChild? row17503Orientation.signs box17503_5_gram969_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram969_left := by decide +kernel

private def box17503_5_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram969_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram969_right : Option (Grid 11) := box17503_5_gram969_rightRows.map Grid.ofRows
private theorem box17503_5_gram969_right_eq : splitChild? row17503Orientation.signs box17503_5_gram969_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram969_right := by decide +kernel

private def box17503_5_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram969_left.bind (run row17503Orientation.signs 8 0x87a187a571a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_5_gram970_run0 : Option (Grid 11) := box17503_5_gram970_run0Rows.map Grid.ofRows
private theorem box17503_5_gram970_run0_eq : (box17503_5_gram969_left.bind (run row17503Orientation.signs 8 0x87a187a571a475a174a17451a25151a8)) = box17503_5_gram970_run0 := by decide +kernel

private theorem box17503_5_gram970_run : box17503_5_gram969_left.bind (run row17503Orientation.signs 8 0x87a187a571a475a174a17451a25151a8) = box17503_5_gram970_run0 :=
  box17503_5_gram970_run0_eq

private def box17503_5_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram970_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram970_left : Option (Grid 11) := box17503_5_gram970_leftRows.map Grid.ofRows
private theorem box17503_5_gram970_left_eq : splitChild? row17503Orientation.signs box17503_5_gram970_run0 0 0 1 8 (184433201313025) false = box17503_5_gram970_left := by decide +kernel

private def box17503_5_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram970_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram970_right : Option (Grid 11) := box17503_5_gram970_rightRows.map Grid.ofRows
private theorem box17503_5_gram970_right_eq : splitChild? row17503Orientation.signs box17503_5_gram970_run0 0 0 1 8 (184433201313025) true = box17503_5_gram970_right := by decide +kernel

private def box17503_5_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram970_left.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram971_run0 : Option (Grid 11) := box17503_5_gram971_run0Rows.map Grid.ofRows
private theorem box17503_5_gram971_run0_eq : (box17503_5_gram970_left.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_5_gram971_run0 := by decide +kernel

private def box17503_5_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram971_run0.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram971_run8 : Option (Grid 11) := box17503_5_gram971_run8Rows.map Grid.ofRows
private theorem box17503_5_gram971_run8_eq : (box17503_5_gram971_run0.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a8)) = box17503_5_gram971_run8 := by decide +kernel

private def box17503_5_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram971_run8.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a1))).map Grid.toRows)
private def box17503_5_gram971_run16 : Option (Grid 11) := box17503_5_gram971_run16Rows.map Grid.ofRows
private theorem box17503_5_gram971_run16_eq : (box17503_5_gram971_run8.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a1)) = box17503_5_gram971_run16 := by decide +kernel

private def box17503_5_gram971_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram971_run16.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a28592859543))).map Grid.toRows)
private def box17503_5_gram971_run24 : Option (Grid 11) := box17503_5_gram971_run24Rows.map Grid.ofRows
private theorem box17503_5_gram971_run24_eq : (box17503_5_gram971_run16.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a28592859543)) = box17503_5_gram971_run24 := by decide +kernel

private def box17503_5_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram971_run24.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8))).map Grid.toRows)
private def box17503_5_gram971_run32 : Option (Grid 11) := box17503_5_gram971_run32Rows.map Grid.ofRows
private theorem box17503_5_gram971_run32_eq : (box17503_5_gram971_run24.bind (run row17503Orientation.signs 8 0x943242a1a2712180321082a932a921a993a892a8)) = box17503_5_gram971_run32 := by decide +kernel

private def box17503_5_gram971_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram971_run32.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_5_gram971_run40 : Option (Grid 11) := box17503_5_gram971_run40Rows.map Grid.ofRows
private theorem box17503_5_gram971_run40_eq : (box17503_5_gram971_run32.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_5_gram971_run40 := by decide +kernel

private theorem box17503_5_gram971_run : box17503_5_gram970_left.bind (run row17503Orientation.signs 42 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031) = box17503_5_gram971_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031 box17503_5_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a8 box17503_5_gram971_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a1 box17503_5_gram971_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a28592859543 box17503_5_gram971_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a1a2712180321082a932a921a993a892a8 box17503_5_gram971_run32_eq (box17503_5_gram971_run40_eq)))))

def box17503_5_gram971 : Tree 11 := .close 42 0x943242a1a2712180321082a932a921a993a892a8a298429882a772969276a2859285954397a17251a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_5_gram971_checked : box17503_5_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram970_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram971_run (by decide +kernel)

private def box17503_5_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram970_right.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram972_run0 : Option (Grid 11) := box17503_5_gram972_run0Rows.map Grid.ofRows
private theorem box17503_5_gram972_run0_eq : (box17503_5_gram970_right.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a851a89184918384a1a3819381a0818031)) = box17503_5_gram972_run0 := by decide +kernel

private def box17503_5_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram972_run0.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a8))).map Grid.toRows)
private def box17503_5_gram972_run8 : Option (Grid 11) := box17503_5_gram972_run8Rows.map Grid.ofRows
private theorem box17503_5_gram972_run8_eq : (box17503_5_gram972_run0.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a8)) = box17503_5_gram972_run8 := by decide +kernel

private def box17503_5_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram972_run8.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285))).map Grid.toRows)
private def box17503_5_gram972_run16 : Option (Grid 11) := box17503_5_gram972_run16Rows.map Grid.ofRows
private theorem box17503_5_gram972_run16_eq : (box17503_5_gram972_run8.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285)) = box17503_5_gram972_run16 := by decide +kernel

private def box17503_5_gram972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram972_run16.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a285))).map Grid.toRows)
private def box17503_5_gram972_run24 : Option (Grid 11) := box17503_5_gram972_run24Rows.map Grid.ofRows
private theorem box17503_5_gram972_run24_eq : (box17503_5_gram972_run16.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a285)) = box17503_5_gram972_run24 := by decide +kernel

private def box17503_5_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram972_run24.bind (run row17503Orientation.signs 7 0x82a992a8a29882a772969276a285))).map Grid.toRows)
private def box17503_5_gram972_run32 : Option (Grid 11) := box17503_5_gram972_run32Rows.map Grid.ofRows
private theorem box17503_5_gram972_run32_eq : (box17503_5_gram972_run24.bind (run row17503Orientation.signs 7 0x82a992a8a29882a772969276a285)) = box17503_5_gram972_run32 := by decide +kernel

private theorem box17503_5_gram972_run : box17503_5_gram970_right.bind (run row17503Orientation.signs 39 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a851a89184918384a1a3819381a0818031) = box17503_5_gram972_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a851a89184918384a1a3819381a0818031 box17503_5_gram972_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a8 box17503_5_gram972_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285 box17503_5_gram972_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a285 box17503_5_gram972_run24_eq (box17503_5_gram972_run32_eq))))

def box17503_5_gram972 : Tree 11 := .close 39 0x82a992a8a29882a772969276a28592857251a94182a021a097a895a8a2859184849391839543a94182a093a8a285918375a154a14381a94182a093a853a851a89184918384a1a3819381a0818031
private theorem box17503_5_gram972_checked : box17503_5_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram972_run (by decide +kernel)

def box17503_5_gram970 : Tree 11 := .split 8 0x87a187a571a475a174a17451a25151a8 1 8 (184433201313025) box17503_5_gram971 box17503_5_gram972
private theorem box17503_5_gram970_checked : box17503_5_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram969_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram970_run box17503_5_gram970_left_eq box17503_5_gram970_right_eq box17503_5_gram971_checked box17503_5_gram972_checked

private def box17503_5_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram969_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a475a174a19381745151a8918484a1a381))).map Grid.toRows)
private def box17503_5_gram973_run0 : Option (Grid 11) := box17503_5_gram973_run0Rows.map Grid.ofRows
private theorem box17503_5_gram973_run0_eq : (box17503_5_gram969_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a475a174a19381745151a8918484a1a381)) = box17503_5_gram973_run0 := by decide +kernel

private def box17503_5_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a4))).map Grid.toRows)
private def box17503_5_gram973_run8 : Option (Grid 11) := box17503_5_gram973_run8Rows.map Grid.ofRows
private theorem box17503_5_gram973_run8_eq : (box17503_5_gram973_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a4)) = box17503_5_gram973_run8 := by decide +kernel

private def box17503_5_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8))).map Grid.toRows)
private def box17503_5_gram973_run16 : Option (Grid 11) := box17503_5_gram973_run16Rows.map Grid.ofRows
private theorem box17503_5_gram973_run16_eq : (box17503_5_gram973_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8)) = box17503_5_gram973_run16 := by decide +kernel

private def box17503_5_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_5_gram973_run24 : Option (Grid 11) := box17503_5_gram973_run24Rows.map Grid.ofRows
private theorem box17503_5_gram973_run24_eq : (box17503_5_gram973_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941)) = box17503_5_gram973_run24 := by decide +kernel

private def box17503_5_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_run24.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_5_gram973_run32 : Option (Grid 11) := box17503_5_gram973_run32Rows.map Grid.ofRows
private theorem box17503_5_gram973_run32_eq : (box17503_5_gram973_run24.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a89183)) = box17503_5_gram973_run32 := by decide +kernel

private theorem box17503_5_gram973_run : box17503_5_gram969_right.bind (run row17503Orientation.signs 39 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a475a174a19381745151a8918484a1a381) = box17503_5_gram973_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a475a174a19381745151a8918484a1a381 box17503_5_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a4 box17503_5_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8 box17503_5_gram973_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941 box17503_5_gram973_run24_eq (box17503_5_gram973_run32_eq))))

private def box17503_5_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram973_run32 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram973_left : Option (Grid 11) := box17503_5_gram973_leftRows.map Grid.ofRows
private theorem box17503_5_gram973_left_eq : splitChild? row17503Orientation.signs box17503_5_gram973_run32 0 0 1 8 (184433201313025) false = box17503_5_gram973_left := by decide +kernel

private def box17503_5_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram973_run32 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram973_right : Option (Grid 11) := box17503_5_gram973_rightRows.map Grid.ofRows
private theorem box17503_5_gram973_right_eq : splitChild? row17503Orientation.signs box17503_5_gram973_run32 0 0 1 8 (184433201313025) true = box17503_5_gram973_right := by decide +kernel

private def box17503_5_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251215097a875a893a851a850a8a087918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram974_run0 : Option (Grid 11) := box17503_5_gram974_run0Rows.map Grid.ofRows
private theorem box17503_5_gram974_run0_eq : (box17503_5_gram973_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251215097a875a893a851a850a8a087918487a184a1a381a0818031)) = box17503_5_gram974_run0 := by decide +kernel

private def box17503_5_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram974_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251215097a875a893a851a8))).map Grid.toRows)
private def box17503_5_gram974_run8 : Option (Grid 11) := box17503_5_gram974_run8Rows.map Grid.ofRows
private theorem box17503_5_gram974_run8_eq : (box17503_5_gram974_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251215097a875a893a851a8)) = box17503_5_gram974_run8 := by decide +kernel

private def box17503_5_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram974_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_5_gram974_run16 : Option (Grid 11) := box17503_5_gram974_run16Rows.map Grid.ofRows
private theorem box17503_5_gram974_run16_eq : (box17503_5_gram974_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_5_gram974_run16 := by decide +kernel

private theorem box17503_5_gram974_run : box17503_5_gram973_left.bind (run row17503Orientation.signs 19 0x321032a921a99276a2517251215097a875a893a851a850a8a087918487a184a1a381a0818031) = box17503_5_gram974_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a99276a2517251215097a875a893a851a850a8a087918487a184a1a381a0818031 box17503_5_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a99276a2517251215097a875a893a851a8 box17503_5_gram974_run8_eq (box17503_5_gram974_run16_eq))

def box17503_5_gram974 : Tree 11 := .close 19 0x321032a921a99276a2517251215097a875a893a851a850a8a087918487a184a1a381a0818031
private theorem box17503_5_gram974_checked : box17503_5_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram973_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram974_run (by decide +kernel)

private def box17503_5_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram973_right.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a891848493918384a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_5_gram975_run0 : Option (Grid 11) := box17503_5_gram975_run0Rows.map Grid.ofRows
private theorem box17503_5_gram975_run0_eq : (box17503_5_gram973_right.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a891848493918384a1a3814381a081a9418031)) = box17503_5_gram975_run0 := by decide +kernel

private def box17503_5_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram975_run0.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a89184))).map Grid.toRows)
private def box17503_5_gram975_run8 : Option (Grid 11) := box17503_5_gram975_run8Rows.map Grid.ofRows
private theorem box17503_5_gram975_run8_eq : (box17503_5_gram975_run0.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a89184)) = box17503_5_gram975_run8 := by decide +kernel

private def box17503_5_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram975_run8.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1))).map Grid.toRows)
private def box17503_5_gram975_run16 : Option (Grid 11) := box17503_5_gram975_run16Rows.map Grid.ofRows
private theorem box17503_5_gram975_run16_eq : (box17503_5_gram975_run8.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1)) = box17503_5_gram975_run16 := by decide +kernel

private def box17503_5_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram975_run16.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a1))).map Grid.toRows)
private def box17503_5_gram975_run24 : Option (Grid 11) := box17503_5_gram975_run24Rows.map Grid.ofRows
private theorem box17503_5_gram975_run24_eq : (box17503_5_gram975_run16.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a1)) = box17503_5_gram975_run24 := by decide +kernel

private def box17503_5_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram975_run24.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a8))).map Grid.toRows)
private def box17503_5_gram975_run32 : Option (Grid 11) := box17503_5_gram975_run32Rows.map Grid.ofRows
private theorem box17503_5_gram975_run32_eq : (box17503_5_gram975_run24.bind (run row17503Orientation.signs 8 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a8)) = box17503_5_gram975_run32 := by decide +kernel

private def box17503_5_gram975_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram975_run32.bind (run row17503Orientation.signs 7 0xa9323291a2519251a941952192a0))).map Grid.toRows)
private def box17503_5_gram975_run40 : Option (Grid 11) := box17503_5_gram975_run40Rows.map Grid.ofRows
private theorem box17503_5_gram975_run40_eq : (box17503_5_gram975_run32.bind (run row17503Orientation.signs 7 0xa9323291a2519251a941952192a0)) = box17503_5_gram975_run40 := by decide +kernel

private theorem box17503_5_gram975_run : box17503_5_gram973_right.bind (run row17503Orientation.signs 47 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a891848493918384a1a3814381a081a9418031) = box17503_5_gram975_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a891848493918384a1a3814381a081a9418031 box17503_5_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a89184 box17503_5_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1 box17503_5_gram975_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a1 box17503_5_gram975_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a8 box17503_5_gram975_run32_eq (box17503_5_gram975_run40_eq)))))

def box17503_5_gram975 : Tree 11 := .close 47 0xa9323291a2519251a941952192a03290a38093809180a2502150952091a890a850a8a09892769285905295a192a17251a94182a097a891a89276918375a1a2517251a94197a893a851a850a891848493918384a1a3814381a081a9418031
private theorem box17503_5_gram975_checked : box17503_5_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram973_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram975_run (by decide +kernel)

def box17503_5_gram973 : Tree 11 := .split 39 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8a941918393a887a1a371a94187a571a475a174a19381745151a8918484a1a381 1 8 (184433201313025) box17503_5_gram974 box17503_5_gram975
private theorem box17503_5_gram973_checked : box17503_5_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram973_run box17503_5_gram973_left_eq box17503_5_gram973_right_eq box17503_5_gram974_checked box17503_5_gram975_checked

def box17503_5_gram969 : Tree 11 := .split 6 0x54a1a94151a8918393819031 8 10 (-30814170640722) box17503_5_gram970 box17503_5_gram973
private theorem box17503_5_gram969_checked : box17503_5_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram968_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram969_run box17503_5_gram969_left_eq box17503_5_gram969_right_eq box17503_5_gram970_checked box17503_5_gram973_checked

private def box17503_5_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram968_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_5_gram976_run0 : Option (Grid 11) := box17503_5_gram976_run0Rows.map Grid.ofRows
private theorem box17503_5_gram976_run0_eq : (box17503_5_gram968_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_5_gram976_run0 := by decide +kernel

private theorem box17503_5_gram976_run : box17503_5_gram968_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_5_gram976_run0 :=
  box17503_5_gram976_run0_eq

private def box17503_5_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram976_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram976_left : Option (Grid 11) := box17503_5_gram976_leftRows.map Grid.ofRows
private theorem box17503_5_gram976_left_eq : splitChild? row17503Orientation.signs box17503_5_gram976_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram976_left := by decide +kernel

private def box17503_5_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram976_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram976_right : Option (Grid 11) := box17503_5_gram976_rightRows.map Grid.ofRows
private theorem box17503_5_gram976_right_eq : splitChild? row17503Orientation.signs box17503_5_gram976_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram976_right := by decide +kernel

private def box17503_5_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram976_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183a25193a851a8a381a941))).map Grid.toRows)
private def box17503_5_gram977_run0 : Option (Grid 11) := box17503_5_gram977_run0Rows.map Grid.ofRows
private theorem box17503_5_gram977_run0_eq : (box17503_5_gram976_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183a25193a851a8a381a941)) = box17503_5_gram977_run0 := by decide +kernel

private def box17503_5_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram977_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_5_gram977_run8 : Option (Grid 11) := box17503_5_gram977_run8Rows.map Grid.ofRows
private theorem box17503_5_gram977_run8_eq : (box17503_5_gram977_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_5_gram977_run8 := by decide +kernel

private theorem box17503_5_gram977_run : box17503_5_gram976_left.bind (run row17503Orientation.signs 12 0x918393a8a941918393a8a9419183a25193a851a8a381a941) = box17503_5_gram977_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393a8a941918393a8a9419183a25193a851a8a381a941 box17503_5_gram977_run0_eq (box17503_5_gram977_run8_eq)

private def box17503_5_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram977_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram977_left : Option (Grid 11) := box17503_5_gram977_leftRows.map Grid.ofRows
private theorem box17503_5_gram977_left_eq : splitChild? row17503Orientation.signs box17503_5_gram977_run8 0 0 1 8 (184433201313025) false = box17503_5_gram977_left := by decide +kernel

private def box17503_5_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram977_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram977_right : Option (Grid 11) := box17503_5_gram977_rightRows.map Grid.ofRows
private theorem box17503_5_gram977_right_eq : splitChild? row17503Orientation.signs box17503_5_gram977_run8 0 0 1 8 (184433201313025) true = box17503_5_gram977_right := by decide +kernel

private def box17503_5_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram977_left.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a850a8918484a140a1a381a08190318031))).map Grid.toRows)
private def box17503_5_gram978_run0 : Option (Grid 11) := box17503_5_gram978_run0Rows.map Grid.ofRows
private theorem box17503_5_gram978_run0_eq : (box17503_5_gram977_left.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a850a8918484a140a1a381a08190318031)) = box17503_5_gram978_run0 := by decide +kernel

private def box17503_5_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram978_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a8))).map Grid.toRows)
private def box17503_5_gram978_run8 : Option (Grid 11) := box17503_5_gram978_run8Rows.map Grid.ofRows
private theorem box17503_5_gram978_run8_eq : (box17503_5_gram978_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a8)) = box17503_5_gram978_run8 := by decide +kernel

private def box17503_5_gram978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram978_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285))).map Grid.toRows)
private def box17503_5_gram978_run16 : Option (Grid 11) := box17503_5_gram978_run16Rows.map Grid.ofRows
private theorem box17503_5_gram978_run16_eq : (box17503_5_gram978_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a0418490841040989285905282a095a89285)) = box17503_5_gram978_run16 := by decide +kernel

private def box17503_5_gram978_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram978_run16.bind (run row17503Orientation.signs 4 0x8094905250a1a041))).map Grid.toRows)
private def box17503_5_gram978_run24 : Option (Grid 11) := box17503_5_gram978_run24Rows.map Grid.ofRows
private theorem box17503_5_gram978_run24_eq : (box17503_5_gram978_run16.bind (run row17503Orientation.signs 4 0x8094905250a1a041)) = box17503_5_gram978_run24 := by decide +kernel

private theorem box17503_5_gram978_run : box17503_5_gram977_left.bind (run row17503Orientation.signs 28 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a850a8918484a140a1a381a08190318031) = box17503_5_gram978_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a850a8918484a140a1a381a08190318031 box17503_5_gram978_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a8 box17503_5_gram978_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905250a1a0418490841040989285905282a095a89285 box17503_5_gram978_run16_eq (box17503_5_gram978_run24_eq)))

def box17503_5_gram978 : Tree 11 := .close 28 0x8094905250a1a0418490841040989285905282a095a89285954354a14381a251a94182a053a851a850a8918484a140a1a381a08190318031
private theorem box17503_5_gram978_checked : box17503_5_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram977_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram978_run (by decide +kernel)

private def box17503_5_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram977_right.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a8918384a150a140a1a381a081a94190318031))).map Grid.toRows)
private def box17503_5_gram979_run0 : Option (Grid 11) := box17503_5_gram979_run0Rows.map Grid.ofRows
private theorem box17503_5_gram979_run0_eq : (box17503_5_gram977_right.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a8918384a150a140a1a381a081a94190318031)) = box17503_5_gram979_run0 := by decide +kernel

private def box17503_5_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a89183))).map Grid.toRows)
private def box17503_5_gram979_run8 : Option (Grid 11) := box17503_5_gram979_run8Rows.map Grid.ofRows
private theorem box17503_5_gram979_run8_eq : (box17503_5_gram979_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a89183)) = box17503_5_gram979_run8 := by decide +kernel

private def box17503_5_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381))).map Grid.toRows)
private def box17503_5_gram979_run16 : Option (Grid 11) := box17503_5_gram979_run16Rows.map Grid.ofRows
private theorem box17503_5_gram979_run16_eq : (box17503_5_gram979_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381)) = box17503_5_gram979_run16 := by decide +kernel

private def box17503_5_gram979_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183))).map Grid.toRows)
private def box17503_5_gram979_run24 : Option (Grid 11) := box17503_5_gram979_run24Rows.map Grid.ofRows
private theorem box17503_5_gram979_run24_eq : (box17503_5_gram979_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183)) = box17503_5_gram979_run24 := by decide +kernel

private def box17503_5_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a28592858493))).map Grid.toRows)
private def box17503_5_gram979_run32 : Option (Grid 11) := box17503_5_gram979_run32Rows.map Grid.ofRows
private theorem box17503_5_gram979_run32_eq : (box17503_5_gram979_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a28592858493)) = box17503_5_gram979_run32 := by decide +kernel

private def box17503_5_gram979_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0))).map Grid.toRows)
private def box17503_5_gram979_run40 : Option (Grid 11) := box17503_5_gram979_run40Rows.map Grid.ofRows
private theorem box17503_5_gram979_run40_eq : (box17503_5_gram979_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0)) = box17503_5_gram979_run40 := by decide +kernel

private def box17503_5_gram979_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run40.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295))).map Grid.toRows)
private def box17503_5_gram979_run48 : Option (Grid 11) := box17503_5_gram979_run48Rows.map Grid.ofRows
private theorem box17503_5_gram979_run48_eq : (box17503_5_gram979_run40.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295)) = box17503_5_gram979_run48 := by decide +kernel

private def box17503_5_gram979_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run48.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a9809130))).map Grid.toRows)
private def box17503_5_gram979_run56 : Option (Grid 11) := box17503_5_gram979_run56Rows.map Grid.ofRows
private theorem box17503_5_gram979_run56_eq : (box17503_5_gram979_run48.bind (run row17503Orientation.signs 8 0x2054429350435092905292a150a1a2514251a941a04121a0a9809130)) = box17503_5_gram979_run56 := by decide +kernel

private def box17503_5_gram979_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram979_run56.bind (run row17503Orientation.signs 6 0x2054429350435092905292a1))).map Grid.toRows)
private def box17503_5_gram979_run64 : Option (Grid 11) := box17503_5_gram979_run64Rows.map Grid.ofRows
private theorem box17503_5_gram979_run64_eq : (box17503_5_gram979_run56.bind (run row17503Orientation.signs 6 0x2054429350435092905292a1)) = box17503_5_gram979_run64 := by decide +kernel

private theorem box17503_5_gram979_run : box17503_5_gram977_right.bind (run row17503Orientation.signs 70 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a8918384a150a140a1a381a081a94190318031) = box17503_5_gram979_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a8918384a150a140a1a381a081a94190318031 box17503_5_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a89183 box17503_5_gram979_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381 box17503_5_gram979_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183 box17503_5_gram979_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a28592858493 box17503_5_gram979_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0 box17503_5_gram979_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295 box17503_5_gram979_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x2054429350435092905292a150a1a2514251a941a04121a0a9809130 box17503_5_gram979_run56_eq (box17503_5_gram979_run64_eq))))))))

def box17503_5_gram979 : Tree 11 := .close 70 0x2054429350435092905292a150a1a2514251a941a04121a0a98091304310321093a890a8a298429840988295a2859184a943905240a14381a04182a0849095a893a850984098a2859285849390524381a94195a88295928584939183a94182a095a893a89183954354a14381a251a941215093a853a851a850a8918384a150a140a1a381a081a94190318031
private theorem box17503_5_gram979_checked : box17503_5_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram977_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram979_run (by decide +kernel)

def box17503_5_gram977 : Tree 11 := .split 12 0x918393a8a941918393a8a9419183a25193a851a8a381a941 1 8 (184433201313025) box17503_5_gram978 box17503_5_gram979
private theorem box17503_5_gram977_checked : box17503_5_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram976_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram977_run box17503_5_gram977_left_eq box17503_5_gram977_right_eq box17503_5_gram978_checked box17503_5_gram979_checked

private def box17503_5_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram976_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a884a1a381a9419031))).map Grid.toRows)
private def box17503_5_gram980_run0 : Option (Grid 11) := box17503_5_gram980_run0Rows.map Grid.ofRows
private theorem box17503_5_gram980_run0_eq : (box17503_5_gram976_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a884a1a381a9419031)) = box17503_5_gram980_run0 := by decide +kernel

private def box17503_5_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram980_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_5_gram980_run8 : Option (Grid 11) := box17503_5_gram980_run8Rows.map Grid.ofRows
private theorem box17503_5_gram980_run8_eq : (box17503_5_gram980_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_5_gram980_run8 := by decide +kernel

private theorem box17503_5_gram980_run : box17503_5_gram976_right.bind (run row17503Orientation.signs 9 0x918393a8a941918393a884a1a381a9419031) = box17503_5_gram980_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a884a1a381a9419031 box17503_5_gram980_run0_eq (box17503_5_gram980_run8_eq)

private def box17503_5_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram980_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram980_left : Option (Grid 11) := box17503_5_gram980_leftRows.map Grid.ofRows
private theorem box17503_5_gram980_left_eq : splitChild? row17503Orientation.signs box17503_5_gram980_run8 0 0 1 8 (184433201313025) false = box17503_5_gram980_left := by decide +kernel

private def box17503_5_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram980_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram980_right : Option (Grid 11) := box17503_5_gram980_rightRows.map Grid.ofRows
private theorem box17503_5_gram980_right_eq : splitChild? row17503Orientation.signs box17503_5_gram980_run8 0 0 1 8 (184433201313025) true = box17503_5_gram980_right := by decide +kernel

private def box17503_5_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram980_left.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a850a8918484a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_5_gram981_run0 : Option (Grid 11) := box17503_5_gram981_run0Rows.map Grid.ofRows
private theorem box17503_5_gram981_run0_eq : (box17503_5_gram980_left.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a850a8918484a1a3814381a081a9418031)) = box17503_5_gram981_run0 := by decide +kernel

private def box17503_5_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram981_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a8))).map Grid.toRows)
private def box17503_5_gram981_run8 : Option (Grid 11) := box17503_5_gram981_run8Rows.map Grid.ofRows
private theorem box17503_5_gram981_run8_eq : (box17503_5_gram981_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a8)) = box17503_5_gram981_run8 := by decide +kernel

private def box17503_5_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram981_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a8))).map Grid.toRows)
private def box17503_5_gram981_run16 : Option (Grid 11) := box17503_5_gram981_run16Rows.map Grid.ofRows
private theorem box17503_5_gram981_run16_eq : (box17503_5_gram981_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a8)) = box17503_5_gram981_run16 := by decide +kernel

private def box17503_5_gram981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram981_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a8))).map Grid.toRows)
private def box17503_5_gram981_run24 : Option (Grid 11) := box17503_5_gram981_run24Rows.map Grid.ofRows
private theorem box17503_5_gram981_run24_eq : (box17503_5_gram981_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a8)) = box17503_5_gram981_run24 := by decide +kernel

private def box17503_5_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram981_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a8))).map Grid.toRows)
private def box17503_5_gram981_run32 : Option (Grid 11) := box17503_5_gram981_run32Rows.map Grid.ofRows
private theorem box17503_5_gram981_run32_eq : (box17503_5_gram981_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a94121a0a290a980918091a8)) = box17503_5_gram981_run32 := by decide +kernel

private def box17503_5_gram981_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram981_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram981_run40 : Option (Grid 11) := box17503_5_gram981_run40Rows.map Grid.ofRows
private theorem box17503_5_gram981_run40_eq : (box17503_5_gram981_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram981_run40 := by decide +kernel

private theorem box17503_5_gram981_run : box17503_5_gram980_left.bind (run row17503Orientation.signs 41 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a850a8918484a1a3814381a081a9418031) = box17503_5_gram981_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a850a8918484a1a3814381a081a9418031 box17503_5_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a8 box17503_5_gram981_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a8 box17503_5_gram981_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a8 box17503_5_gram981_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a1a94121a0a290a980918091a8 box17503_5_gram981_run32_eq (box17503_5_gram981_run40_eq)))))

def box17503_5_gram981 : Tree 11 := .close 41 0x905295a192a1a94121a0a290a980918091a890a850a8a098a2859052a94182a092a891a8a28592859183a94182a093a891a89183954354a1a251a94193a853a851a850a8918484a1a3814381a081a9418031
private theorem box17503_5_gram981_checked : box17503_5_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram980_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram981_run (by decide +kernel)

private def box17503_5_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram980_right.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a88493918340a1a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram982_run0 : Option (Grid 11) := box17503_5_gram982_run0Rows.map Grid.ofRows
private theorem box17503_5_gram982_run0_eq : (box17503_5_gram980_right.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a88493918340a1a3814381a08150818031)) = box17503_5_gram982_run0 := by decide +kernel

private def box17503_5_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram982_run0.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a8))).map Grid.toRows)
private def box17503_5_gram982_run8 : Option (Grid 11) := box17503_5_gram982_run8Rows.map Grid.ofRows
private theorem box17503_5_gram982_run8_eq : (box17503_5_gram982_run0.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a8)) = box17503_5_gram982_run8 := by decide +kernel

private def box17503_5_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram982_run8.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a0))).map Grid.toRows)
private def box17503_5_gram982_run16 : Option (Grid 11) := box17503_5_gram982_run16Rows.map Grid.ofRows
private theorem box17503_5_gram982_run16_eq : (box17503_5_gram982_run8.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a0)) = box17503_5_gram982_run16 := by decide +kernel

private def box17503_5_gram982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram982_run16.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381))).map Grid.toRows)
private def box17503_5_gram982_run24 : Option (Grid 11) := box17503_5_gram982_run24Rows.map Grid.ofRows
private theorem box17503_5_gram982_run24_eq : (box17503_5_gram982_run16.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381)) = box17503_5_gram982_run24 := by decide +kernel

private def box17503_5_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram982_run24.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a892858493))).map Grid.toRows)
private def box17503_5_gram982_run32 : Option (Grid 11) := box17503_5_gram982_run32Rows.map Grid.ofRows
private theorem box17503_5_gram982_run32_eq : (box17503_5_gram982_run24.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a892858493)) = box17503_5_gram982_run32 := by decide +kernel

private def box17503_5_gram982_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram982_run32.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_5_gram982_run40 : Option (Grid 11) := box17503_5_gram982_run40Rows.map Grid.ofRows
private theorem box17503_5_gram982_run40_eq : (box17503_5_gram982_run32.bind (run row17503Orientation.signs 1 0x4098)) = box17503_5_gram982_run40 := by decide +kernel

private theorem box17503_5_gram982_run : box17503_5_gram980_right.bind (run row17503Orientation.signs 41 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a88493918340a1a3814381a08150818031) = box17503_5_gram982_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a88493918340a1a3814381a08150818031 box17503_5_gram982_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a8 box17503_5_gram982_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a0 box17503_5_gram982_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381 box17503_5_gram982_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094849340939052438195a892858493 box17503_5_gram982_run32_eq (box17503_5_gram982_run40_eq)))))

def box17503_5_gram982 : Tree 11 := .close 41 0x40988094849340939052438195a89285849395434381a94193a891a8849391834381a94193a891a8849391834381a94182a093a891a854a1a251a94153a851a850a88493918340a1a3814381a08150818031
private theorem box17503_5_gram982_checked : box17503_5_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram980_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram982_run (by decide +kernel)

def box17503_5_gram980 : Tree 11 := .split 9 0x918393a8a941918393a884a1a381a9419031 1 8 (184433201313025) box17503_5_gram981 box17503_5_gram982
private theorem box17503_5_gram980_checked : box17503_5_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram976_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram980_run box17503_5_gram980_left_eq box17503_5_gram980_right_eq box17503_5_gram981_checked box17503_5_gram982_checked

def box17503_5_gram976 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-30814170640722) box17503_5_gram977 box17503_5_gram980
private theorem box17503_5_gram976_checked : box17503_5_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram968_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram976_run box17503_5_gram976_left_eq box17503_5_gram976_right_eq box17503_5_gram977_checked box17503_5_gram980_checked

def box17503_5_gram968 : Tree 11 := .split 6 0x918393819183938191838431 1 10 (132957403678015) box17503_5_gram969 box17503_5_gram976
private theorem box17503_5_gram968_checked : box17503_5_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram956_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram968_run box17503_5_gram968_left_eq box17503_5_gram968_right_eq box17503_5_gram969_checked box17503_5_gram976_checked

def box17503_5_gram956 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram957 box17503_5_gram968
theorem box17503_5_gram956_checked : box17503_5_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram955_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram956_run box17503_5_gram956_left_eq box17503_5_gram956_right_eq box17503_5_gram957_checked box17503_5_gram968_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

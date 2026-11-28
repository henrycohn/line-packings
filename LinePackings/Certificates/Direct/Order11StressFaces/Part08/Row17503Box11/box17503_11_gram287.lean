module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram287_run : box17503_11_gram286_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram286_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram286_left

private def box17503_11_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram286_left 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram287_left : Option (Grid 11) := box17503_11_gram287_leftRows.map Grid.ofRows
private theorem box17503_11_gram287_left_eq : splitChild? row17503Orientation.signs box17503_11_gram286_left 0 0 1 10 (74612961007904) false = box17503_11_gram287_left := by decide +kernel

private def box17503_11_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram286_left 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram287_right : Option (Grid 11) := box17503_11_gram287_rightRows.map Grid.ofRows
private theorem box17503_11_gram287_right_eq : splitChild? row17503Orientation.signs box17503_11_gram286_left 0 0 1 10 (74612961007904) true = box17503_11_gram287_right := by decide +kernel

private def box17503_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram287_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram288_run0 : Option (Grid 11) := box17503_11_gram288_run0Rows.map Grid.ofRows
private theorem box17503_11_gram288_run0_eq : (box17503_11_gram287_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram288_run0 := by decide +kernel

private theorem box17503_11_gram288_run : box17503_11_gram287_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram288_run0 :=
  box17503_11_gram288_run0_eq

private def box17503_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram288_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram288_left : Option (Grid 11) := box17503_11_gram288_leftRows.map Grid.ofRows
private theorem box17503_11_gram288_left_eq : splitChild? row17503Orientation.signs box17503_11_gram288_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram288_left := by decide +kernel

private def box17503_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram288_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram288_right : Option (Grid 11) := box17503_11_gram288_rightRows.map Grid.ofRows
private theorem box17503_11_gram288_right_eq : splitChild? row17503Orientation.signs box17503_11_gram288_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram288_right := by decide +kernel

private def box17503_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram288_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285))).map Grid.toRows)
private def box17503_11_gram289_run0 : Option (Grid 11) := box17503_11_gram289_run0Rows.map Grid.ofRows
private theorem box17503_11_gram289_run0_eq : (box17503_11_gram288_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285)) = box17503_11_gram289_run0 := by decide +kernel

private theorem box17503_11_gram289_run : box17503_11_gram288_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285) = box17503_11_gram289_run0 :=
  box17503_11_gram289_run0_eq

private def box17503_11_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram289_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram289_left : Option (Grid 11) := box17503_11_gram289_leftRows.map Grid.ofRows
private theorem box17503_11_gram289_left_eq : splitChild? row17503Orientation.signs box17503_11_gram289_run0 0 0 1 8 (126722505192529) false = box17503_11_gram289_left := by decide +kernel

private def box17503_11_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram289_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram289_right : Option (Grid 11) := box17503_11_gram289_rightRows.map Grid.ofRows
private theorem box17503_11_gram289_right_eq : splitChild? row17503Orientation.signs box17503_11_gram289_run0 0 0 1 8 (126722505192529) true = box17503_11_gram289_right := by decide +kernel

private def box17503_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram289_left.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a8918487a3518350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_11_gram290_run0 : Option (Grid 11) := box17503_11_gram290_run0Rows.map Grid.ofRows
private theorem box17503_11_gram290_run0_eq : (box17503_11_gram289_left.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a8918487a3518350a284a1a381a08187318031)) = box17503_11_gram290_run0 := by decide +kernel

private def box17503_11_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram290_run0.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a89184))).map Grid.toRows)
private def box17503_11_gram290_run8 : Option (Grid 11) := box17503_11_gram290_run8Rows.map Grid.ofRows
private theorem box17503_11_gram290_run8_eq : (box17503_11_gram290_run0.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a89184)) = box17503_11_gram290_run8 := by decide +kernel

private def box17503_11_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram290_run8.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a087))).map Grid.toRows)
private def box17503_11_gram290_run16 : Option (Grid 11) := box17503_11_gram290_run16Rows.map Grid.ofRows
private theorem box17503_11_gram290_run16_eq : (box17503_11_gram290_run8.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a087)) = box17503_11_gram290_run16 := by decide +kernel

private def box17503_11_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram290_run16.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a251))).map Grid.toRows)
private def box17503_11_gram290_run24 : Option (Grid 11) := box17503_11_gram290_run24Rows.map Grid.ofRows
private theorem box17503_11_gram290_run24_eq : (box17503_11_gram290_run16.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a251)) = box17503_11_gram290_run24 := by decide +kernel

private def box17503_11_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram290_run24.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276))).map Grid.toRows)
private def box17503_11_gram290_run32 : Option (Grid 11) := box17503_11_gram290_run32Rows.map Grid.ofRows
private theorem box17503_11_gram290_run32_eq : (box17503_11_gram290_run24.bind (run row17503Orientation.signs 8 0x9281924182a042a021a0a28021a94298a0879276)) = box17503_11_gram290_run32 := by decide +kernel

private def box17503_11_gram290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram290_run32.bind (run row17503Orientation.signs 2 0x92819241))).map Grid.toRows)
private def box17503_11_gram290_run40 : Option (Grid 11) := box17503_11_gram290_run40Rows.map Grid.ofRows
private theorem box17503_11_gram290_run40_eq : (box17503_11_gram290_run32.bind (run row17503Orientation.signs 2 0x92819241)) = box17503_11_gram290_run40 := by decide +kernel

private theorem box17503_11_gram290_run : box17503_11_gram289_left.bind (run row17503Orientation.signs 42 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a8918487a3518350a284a1a381a08187318031) = box17503_11_gram290_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a8918487a3518350a284a1a381a08187318031 box17503_11_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a89184 box17503_11_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a087 box17503_11_gram290_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a251 box17503_11_gram290_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9281924182a042a021a0a28021a94298a0879276 box17503_11_gram290_run32_eq (box17503_11_gram290_run40_eq)))))

def box17503_11_gram290 : Tree 11 := .close 42 0x9281924182a042a021a0a28021a94298a0879276a2857285918475a182a197814081a2518731703184a0a980215050a85187a0877183708387a175a1408175a851a8918487a3518350a284a1a381a08187318031
private theorem box17503_11_gram290_checked : box17503_11_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram289_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram290_run (by decide +kernel)

private def box17503_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram289_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram291_run0 : Option (Grid 11) := box17503_11_gram291_run0Rows.map Grid.ofRows
private theorem box17503_11_gram291_run0_eq : (box17503_11_gram289_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram291_run0 := by decide +kernel

private theorem box17503_11_gram291_run : box17503_11_gram289_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram291_run0 :=
  box17503_11_gram291_run0_eq

private def box17503_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram291_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram291_left : Option (Grid 11) := box17503_11_gram291_leftRows.map Grid.ofRows
private theorem box17503_11_gram291_left_eq : splitChild? row17503Orientation.signs box17503_11_gram291_run0 0 0 1 10 (62136645636465) false = box17503_11_gram291_left := by decide +kernel

private def box17503_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram291_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram291_right : Option (Grid 11) := box17503_11_gram291_rightRows.map Grid.ofRows
private theorem box17503_11_gram291_right_eq : splitChild? row17503Orientation.signs box17503_11_gram291_run0 0 0 1 10 (62136645636465) true = box17503_11_gram291_right := by decide +kernel

private def box17503_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram291_left.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram292_run0 : Option (Grid 11) := box17503_11_gram292_run0Rows.map Grid.ofRows
private theorem box17503_11_gram292_run0_eq : (box17503_11_gram291_left.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081)) = box17503_11_gram292_run0 := by decide +kernel

private def box17503_11_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram292_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a1))).map Grid.toRows)
private def box17503_11_gram292_run8 : Option (Grid 11) := box17503_11_gram292_run8Rows.map Grid.ofRows
private theorem box17503_11_gram292_run8_eq : (box17503_11_gram292_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a1)) = box17503_11_gram292_run8 := by decide +kernel

private def box17503_11_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram292_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781))).map Grid.toRows)
private def box17503_11_gram292_run16 : Option (Grid 11) := box17503_11_gram292_run16Rows.map Grid.ofRows
private theorem box17503_11_gram292_run16_eq : (box17503_11_gram292_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781)) = box17503_11_gram292_run16 := by decide +kernel

private def box17503_11_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram292_run16.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276))).map Grid.toRows)
private def box17503_11_gram292_run24 : Option (Grid 11) := box17503_11_gram292_run24Rows.map Grid.ofRows
private theorem box17503_11_gram292_run24_eq : (box17503_11_gram292_run16.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a0429851879276)) = box17503_11_gram292_run24 := by decide +kernel

private theorem box17503_11_gram292_run : box17503_11_gram291_left.bind (run row17503Orientation.signs 32 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081) = box17503_11_gram292_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081 box17503_11_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a1 box17503_11_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781 box17503_11_gram292_run16_eq (box17503_11_gram292_run24_eq)))

def box17503_11_gram292 : Tree 11 := .close 32 0xa94242a14251a92121a0429851879276a285728575a154a182a0a28582a19781a25151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081
private theorem box17503_11_gram292_checked : box17503_11_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram291_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram292_run (by decide +kernel)

private def box17503_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram291_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371))).map Grid.toRows)
private def box17503_11_gram293_run0 : Option (Grid 11) := box17503_11_gram293_run0Rows.map Grid.ofRows
private theorem box17503_11_gram293_run0_eq : (box17503_11_gram291_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371)) = box17503_11_gram293_run0 := by decide +kernel

private theorem box17503_11_gram293_run : box17503_11_gram291_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371) = box17503_11_gram293_run0 :=
  box17503_11_gram293_run0_eq

private def box17503_11_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram293_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram293_left : Option (Grid 11) := box17503_11_gram293_leftRows.map Grid.ofRows
private theorem box17503_11_gram293_left_eq : splitChild? row17503Orientation.signs box17503_11_gram293_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram293_left := by decide +kernel

private def box17503_11_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram293_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram293_right : Option (Grid 11) := box17503_11_gram293_rightRows.map Grid.ofRows
private theorem box17503_11_gram293_right_eq : splitChild? row17503Orientation.signs box17503_11_gram293_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram293_right := by decide +kernel

private def box17503_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram293_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a882a59384918484a1a3814381a08184a0))).map Grid.toRows)
private def box17503_11_gram294_run0 : Option (Grid 11) := box17503_11_gram294_run0Rows.map Grid.ofRows
private theorem box17503_11_gram294_run0_eq : (box17503_11_gram293_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a882a59384918484a1a3814381a08184a0)) = box17503_11_gram294_run0 := by decide +kernel

private def box17503_11_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram294_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a8))).map Grid.toRows)
private def box17503_11_gram294_run8 : Option (Grid 11) := box17503_11_gram294_run8Rows.map Grid.ofRows
private theorem box17503_11_gram294_run8_eq : (box17503_11_gram294_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a8)) = box17503_11_gram294_run8 := by decide +kernel

private def box17503_11_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram294_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a1))).map Grid.toRows)
private def box17503_11_gram294_run16 : Option (Grid 11) := box17503_11_gram294_run16Rows.map Grid.ofRows
private theorem box17503_11_gram294_run16_eq : (box17503_11_gram294_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a1)) = box17503_11_gram294_run16 := by decide +kernel

private def box17503_11_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram294_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a92142a02130))).map Grid.toRows)
private def box17503_11_gram294_run24 : Option (Grid 11) := box17503_11_gram294_run24Rows.map Grid.ofRows
private theorem box17503_11_gram294_run24_eq : (box17503_11_gram294_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a92142a02130)) = box17503_11_gram294_run24 := by decide +kernel

private theorem box17503_11_gram294_run : box17503_11_gram293_left.bind (run row17503Orientation.signs 30 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a882a59384918484a1a3814381a08184a0) = box17503_11_gram294_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a882a59384918484a1a3814381a08184a0 box17503_11_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a8 box17503_11_gram294_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a1 box17503_11_gram294_run16_eq (box17503_11_gram294_run24_eq)))

def box17503_11_gram294 : Tree 11 := .close 30 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809083904375a14381a25151a882a59384918484a1a3814381a08184a0
private theorem box17503_11_gram294_checked : box17503_11_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram293_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram294_run (by decide +kernel)

private def box17503_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram293_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a851a8a0877183708387a184a140a1a081))).map Grid.toRows)
private def box17503_11_gram295_run0 : Option (Grid 11) := box17503_11_gram295_run0Rows.map Grid.ofRows
private theorem box17503_11_gram295_run0_eq : (box17503_11_gram293_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a851a8a0877183708387a184a140a1a081)) = box17503_11_gram295_run0 := by decide +kernel

private def box17503_11_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram295_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a8))).map Grid.toRows)
private def box17503_11_gram295_run8 : Option (Grid 11) := box17503_11_gram295_run8Rows.map Grid.ofRows
private theorem box17503_11_gram295_run8_eq : (box17503_11_gram295_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a8)) = box17503_11_gram295_run8 := by decide +kernel

private def box17503_11_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram295_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a19781))).map Grid.toRows)
private def box17503_11_gram295_run16 : Option (Grid 11) := box17503_11_gram295_run16Rows.map Grid.ofRows
private theorem box17503_11_gram295_run16_eq : (box17503_11_gram295_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a984918475a19781)) = box17503_11_gram295_run16 := by decide +kernel

private def box17503_11_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram295_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_11_gram295_run24 : Option (Grid 11) := box17503_11_gram295_run24Rows.map Grid.ofRows
private theorem box17503_11_gram295_run24_eq : (box17503_11_gram295_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_11_gram295_run24 := by decide +kernel

private theorem box17503_11_gram295_run : box17503_11_gram293_right.bind (run row17503Orientation.signs 25 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a851a8a0877183708387a184a140a1a081) = box17503_11_gram295_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a851a8a0877183708387a184a140a1a081 box17503_11_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a8 box17503_11_gram295_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a2857285a984918475a19781 box17503_11_gram295_run16_eq (box17503_11_gram295_run24_eq)))

def box17503_11_gram295 : Tree 11 := .close 25 0xa21021a99276a2857285a984918475a1978184a082a0518791844081a25184a075a851a8a0877183708387a184a140a1a081
private theorem box17503_11_gram295_checked : box17503_11_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram293_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram295_run (by decide +kernel)

def box17503_11_gram293 : Tree 11 := .split 4 0x51a050a8a081a371 8 10 (-136994537865101) box17503_11_gram294 box17503_11_gram295
private theorem box17503_11_gram293_checked : box17503_11_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram291_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram293_run box17503_11_gram293_left_eq box17503_11_gram293_right_eq box17503_11_gram294_checked box17503_11_gram295_checked

def box17503_11_gram291 : Tree 11 := .split 1 0x8031 1 10 (62136645636465) box17503_11_gram292 box17503_11_gram293
private theorem box17503_11_gram291_checked : box17503_11_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram291_run box17503_11_gram291_left_eq box17503_11_gram291_right_eq box17503_11_gram292_checked box17503_11_gram293_checked

def box17503_11_gram289 : Tree 11 := .split 4 0x75a853a882a5a285 1 8 (126722505192529) box17503_11_gram290 box17503_11_gram291
private theorem box17503_11_gram289_checked : box17503_11_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram289_run box17503_11_gram289_left_eq box17503_11_gram289_right_eq box17503_11_gram290_checked box17503_11_gram291_checked

private theorem box17503_11_gram296_run : box17503_11_gram288_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram288_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram288_right

private def box17503_11_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram288_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram296_left : Option (Grid 11) := box17503_11_gram296_leftRows.map Grid.ofRows
private theorem box17503_11_gram296_left_eq : splitChild? row17503Orientation.signs box17503_11_gram288_right 0 0 1 8 (126722505192529) false = box17503_11_gram296_left := by decide +kernel

private def box17503_11_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram288_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram296_right : Option (Grid 11) := box17503_11_gram296_rightRows.map Grid.ofRows
private theorem box17503_11_gram296_right_eq : splitChild? row17503Orientation.signs box17503_11_gram288_right 0 0 1 8 (126722505192529) true = box17503_11_gram296_right := by decide +kernel

private def box17503_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram296_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram297_run0 : Option (Grid 11) := box17503_11_gram297_run0Rows.map Grid.ofRows
private theorem box17503_11_gram297_run0_eq : (box17503_11_gram296_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram297_run0 := by decide +kernel

private theorem box17503_11_gram297_run : box17503_11_gram296_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram297_run0 :=
  box17503_11_gram297_run0_eq

def box17503_11_gram297 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram297_checked : box17503_11_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram297_run (by decide +kernel)

private def box17503_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram296_right.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a08771835183708387a1408175a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram298_run0 : Option (Grid 11) := box17503_11_gram298_run0Rows.map Grid.ofRows
private theorem box17503_11_gram298_run0_eq : (box17503_11_gram296_right.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a08771835183708387a1408175a887a384a1a381a0818031)) = box17503_11_gram298_run0 := by decide +kernel

private def box17503_11_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram298_run0.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a087718351837083))).map Grid.toRows)
private def box17503_11_gram298_run8 : Option (Grid 11) := box17503_11_gram298_run8Rows.map Grid.ofRows
private theorem box17503_11_gram298_run8_eq : (box17503_11_gram298_run0.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a087718351837083)) = box17503_11_gram298_run8 := by decide +kernel

private def box17503_11_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram298_run8.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251))).map Grid.toRows)
private def box17503_11_gram298_run16 : Option (Grid 11) := box17503_11_gram298_run16Rows.map Grid.ofRows
private theorem box17503_11_gram298_run16_eq : (box17503_11_gram298_run8.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251)) = box17503_11_gram298_run16 := by decide +kernel

private def box17503_11_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram298_run16.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0))).map Grid.toRows)
private def box17503_11_gram298_run24 : Option (Grid 11) := box17503_11_gram298_run24Rows.map Grid.ofRows
private theorem box17503_11_gram298_run24_eq : (box17503_11_gram298_run16.bind (run row17503Orientation.signs 8 0x924142a021a021a942989276a285728591a275a1a25182a021a0)) = box17503_11_gram298_run24 := by decide +kernel

private def box17503_11_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram298_run24.bind (run row17503Orientation.signs 5 0x924142a021a021a94298))).map Grid.toRows)
private def box17503_11_gram298_run32 : Option (Grid 11) := box17503_11_gram298_run32Rows.map Grid.ofRows
private theorem box17503_11_gram298_run32_eq : (box17503_11_gram298_run24.bind (run row17503Orientation.signs 5 0x924142a021a021a94298)) = box17503_11_gram298_run32 := by decide +kernel

private theorem box17503_11_gram298_run : box17503_11_gram296_right.bind (run row17503Orientation.signs 37 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a08771835183708387a1408175a887a384a1a381a0818031) = box17503_11_gram298_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a08771835183708387a1408175a887a384a1a381a0818031 box17503_11_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a087718351837083 box17503_11_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251 box17503_11_gram298_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x924142a021a021a942989276a285728591a275a1a25182a021a0 box17503_11_gram298_run24_eq (box17503_11_gram298_run32_eq))))

def box17503_11_gram298 : Tree 11 := .close 37 0x924142a021a021a942989276a285728591a275a1a25182a021a0a98051879276a28582a19781a2517251904175a851a85187a08771835183708387a1408175a887a384a1a381a0818031
private theorem box17503_11_gram298_checked : box17503_11_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram296_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram298_run (by decide +kernel)

def box17503_11_gram296 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram297 box17503_11_gram298
private theorem box17503_11_gram296_checked : box17503_11_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram288_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram296_run box17503_11_gram296_left_eq box17503_11_gram296_right_eq box17503_11_gram297_checked box17503_11_gram298_checked

def box17503_11_gram288 : Tree 11 := .split 3 0xa041408184a1 8 10 (-124518222493662) box17503_11_gram289 box17503_11_gram296
private theorem box17503_11_gram288_checked : box17503_11_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram287_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram288_run box17503_11_gram288_left_eq box17503_11_gram288_right_eq box17503_11_gram289_checked box17503_11_gram296_checked

private def box17503_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram287_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_11_gram299_run0 : Option (Grid 11) := box17503_11_gram299_run0Rows.map Grid.ofRows
private theorem box17503_11_gram299_run0_eq : (box17503_11_gram287_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_11_gram299_run0 := by decide +kernel

private theorem box17503_11_gram299_run : box17503_11_gram287_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_11_gram299_run0 :=
  box17503_11_gram299_run0_eq

private def box17503_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram299_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram299_left : Option (Grid 11) := box17503_11_gram299_leftRows.map Grid.ofRows
private theorem box17503_11_gram299_left_eq : splitChild? row17503Orientation.signs box17503_11_gram299_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram299_left := by decide +kernel

private def box17503_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram299_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram299_right : Option (Grid 11) := box17503_11_gram299_rightRows.map Grid.ofRows
private theorem box17503_11_gram299_right_eq : splitChild? row17503Orientation.signs box17503_11_gram299_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram299_right := by decide +kernel

private def box17503_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram299_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_11_gram300_run0 : Option (Grid 11) := box17503_11_gram300_run0Rows.map Grid.ofRows
private theorem box17503_11_gram300_run0_eq : (box17503_11_gram299_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_11_gram300_run0 := by decide +kernel

private theorem box17503_11_gram300_run : box17503_11_gram299_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_11_gram300_run0 :=
  box17503_11_gram300_run0_eq

private def box17503_11_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram300_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram300_left : Option (Grid 11) := box17503_11_gram300_leftRows.map Grid.ofRows
private theorem box17503_11_gram300_left_eq : splitChild? row17503Orientation.signs box17503_11_gram300_run0 0 0 1 8 (126722505192529) false = box17503_11_gram300_left := by decide +kernel

private def box17503_11_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram300_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram300_right : Option (Grid 11) := box17503_11_gram300_rightRows.map Grid.ofRows
private theorem box17503_11_gram300_right_eq : splitChild? row17503Orientation.signs box17503_11_gram300_run0 0 0 1 8 (126722505192529) true = box17503_11_gram300_right := by decide +kernel

private def box17503_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram300_left.bind (run row17503Orientation.signs 4 0xa041408187318031))).map Grid.toRows)
private def box17503_11_gram301_run0 : Option (Grid 11) := box17503_11_gram301_run0Rows.map Grid.ofRows
private theorem box17503_11_gram301_run0_eq : (box17503_11_gram300_left.bind (run row17503Orientation.signs 4 0xa041408187318031)) = box17503_11_gram301_run0 := by decide +kernel

private theorem box17503_11_gram301_run : box17503_11_gram300_left.bind (run row17503Orientation.signs 4 0xa041408187318031) = box17503_11_gram301_run0 :=
  box17503_11_gram301_run0_eq

private def box17503_11_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram301_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram301_left : Option (Grid 11) := box17503_11_gram301_leftRows.map Grid.ofRows
private theorem box17503_11_gram301_left_eq : splitChild? row17503Orientation.signs box17503_11_gram301_run0 0 0 1 10 (87089276379343) false = box17503_11_gram301_left := by decide +kernel

private def box17503_11_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram301_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram301_right : Option (Grid 11) := box17503_11_gram301_rightRows.map Grid.ofRows
private theorem box17503_11_gram301_right_eq : splitChild? row17503Orientation.signs box17503_11_gram301_run0 0 0 1 10 (87089276379343) true = box17503_11_gram301_right := by decide +kernel

private def box17503_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram301_left.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a0874081873175a87183708387a184a1a081))).map Grid.toRows)
private def box17503_11_gram302_run0 : Option (Grid 11) := box17503_11_gram302_run0Rows.map Grid.ofRows
private theorem box17503_11_gram302_run0_eq : (box17503_11_gram301_left.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a0874081873175a87183708387a184a1a081)) = box17503_11_gram302_run0 := by decide +kernel

private def box17503_11_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram302_run0.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a087))).map Grid.toRows)
private def box17503_11_gram302_run8 : Option (Grid 11) := box17503_11_gram302_run8Rows.map Grid.ofRows
private theorem box17503_11_gram302_run8_eq : (box17503_11_gram302_run0.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a087)) = box17503_11_gram302_run8 := by decide +kernel

private def box17503_11_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram302_run8.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0))).map Grid.toRows)
private def box17503_11_gram302_run16 : Option (Grid 11) := box17503_11_gram302_run16Rows.map Grid.ofRows
private theorem box17503_11_gram302_run16_eq : (box17503_11_gram302_run8.bind (run row17503Orientation.signs 8 0x218082402130321021a942989276a285728575a1978182a042a0)) = box17503_11_gram302_run16 := by decide +kernel

private def box17503_11_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram302_run16.bind (run row17503Orientation.signs 5 0x218082402130321021a9))).map Grid.toRows)
private def box17503_11_gram302_run24 : Option (Grid 11) := box17503_11_gram302_run24Rows.map Grid.ofRows
private theorem box17503_11_gram302_run24_eq : (box17503_11_gram302_run16.bind (run row17503Orientation.signs 5 0x218082402130321021a9)) = box17503_11_gram302_run24 := by decide +kernel

private theorem box17503_11_gram302_run : box17503_11_gram301_left.bind (run row17503Orientation.signs 29 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a0874081873175a87183708387a184a1a081) = box17503_11_gram302_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a0874081873175a87183708387a184a1a081 box17503_11_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a087 box17503_11_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x218082402130321021a942989276a285728575a1978182a042a0 box17503_11_gram302_run16_eq (box17503_11_gram302_run24_eq)))

def box17503_11_gram302 : Tree 11 := .close 29 0x218082402130321021a942989276a285728575a1978182a042a0a285918482a1a25184a0a9805187a0874081873175a87183708387a184a1a081
private theorem box17503_11_gram302_checked : box17503_11_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram302_run (by decide +kernel)

private def box17503_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram301_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081))).map Grid.toRows)
private def box17503_11_gram303_run0 : Option (Grid 11) := box17503_11_gram303_run0Rows.map Grid.ofRows
private theorem box17503_11_gram303_run0_eq : (box17503_11_gram301_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081)) = box17503_11_gram303_run0 := by decide +kernel

private theorem box17503_11_gram303_run : box17503_11_gram301_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081) = box17503_11_gram303_run0 :=
  box17503_11_gram303_run0_eq

private def box17503_11_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram303_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram303_left : Option (Grid 11) := box17503_11_gram303_leftRows.map Grid.ofRows
private theorem box17503_11_gram303_left_eq : splitChild? row17503Orientation.signs box17503_11_gram303_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram303_left := by decide +kernel

private def box17503_11_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram303_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram303_right : Option (Grid 11) := box17503_11_gram303_rightRows.map Grid.ofRows
private theorem box17503_11_gram303_right_eq : splitChild? row17503Orientation.signs box17503_11_gram303_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram303_right := by decide +kernel

private def box17503_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram303_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a251904184a075a851a882a59184a381a08184a0))).map Grid.toRows)
private def box17503_11_gram304_run0 : Option (Grid 11) := box17503_11_gram304_run0Rows.map Grid.ofRows
private theorem box17503_11_gram304_run0_eq : (box17503_11_gram303_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a251904184a075a851a882a59184a381a08184a0)) = box17503_11_gram304_run0 := by decide +kernel

private def box17503_11_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram304_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a2519041))).map Grid.toRows)
private def box17503_11_gram304_run8 : Option (Grid 11) := box17503_11_gram304_run8Rows.map Grid.ofRows
private theorem box17503_11_gram304_run8_eq : (box17503_11_gram304_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a2519041)) = box17503_11_gram304_run8 := by decide +kernel

private def box17503_11_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram304_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a285))).map Grid.toRows)
private def box17503_11_gram304_run16 : Option (Grid 11) := box17503_11_gram304_run16Rows.map Grid.ofRows
private theorem box17503_11_gram304_run16_eq : (box17503_11_gram304_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a02130321021a932a84298927672a5a285)) = box17503_11_gram304_run16 := by decide +kernel

private def box17503_11_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram304_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a92142a0))).map Grid.toRows)
private def box17503_11_gram304_run24 : Option (Grid 11) := box17503_11_gram304_run24Rows.map Grid.ofRows
private theorem box17503_11_gram304_run24_eq : (box17503_11_gram304_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a92142a0)) = box17503_11_gram304_run24 := by decide +kernel

private theorem box17503_11_gram304_run : box17503_11_gram303_left.bind (run row17503Orientation.signs 29 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a251904184a075a851a882a59184a381a08184a0) = box17503_11_gram304_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a251904184a075a851a882a59184a381a08184a0 box17503_11_gram304_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a2519041 box17503_11_gram304_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a142a1a92142a02130321021a932a84298927672a5a285 box17503_11_gram304_run16_eq (box17503_11_gram304_run24_eq)))

def box17503_11_gram304 : Tree 11 := .close 29 0xa94292a142a1a92142a02130321021a932a84298927672a5a28597a182a0a9809184908475a1a251904184a075a851a882a59184a381a08184a0
private theorem box17503_11_gram304_checked : box17503_11_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram304_run (by decide +kernel)

private def box17503_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram303_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a851a89184718387a184a1a081408184a0))).map Grid.toRows)
private def box17503_11_gram305_run0 : Option (Grid 11) := box17503_11_gram305_run0Rows.map Grid.ofRows
private theorem box17503_11_gram305_run0_eq : (box17503_11_gram303_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a851a89184718387a184a1a081408184a0)) = box17503_11_gram305_run0 := by decide +kernel

private def box17503_11_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram305_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a8))).map Grid.toRows)
private def box17503_11_gram305_run8 : Option (Grid 11) := box17503_11_gram305_run8Rows.map Grid.ofRows
private theorem box17503_11_gram305_run8_eq : (box17503_11_gram305_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a8)) = box17503_11_gram305_run8 := by decide +kernel

private def box17503_11_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram305_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a2859184))).map Grid.toRows)
private def box17503_11_gram305_run16 : Option (Grid 11) := box17503_11_gram305_run16Rows.map Grid.ofRows
private theorem box17503_11_gram305_run16_eq : (box17503_11_gram305_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a2859184)) = box17503_11_gram305_run16 := by decide +kernel

private def box17503_11_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram305_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0))).map Grid.toRows)
private def box17503_11_gram305_run24 : Option (Grid 11) := box17503_11_gram305_run24Rows.map Grid.ofRows
private theorem box17503_11_gram305_run24_eq : (box17503_11_gram305_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a281a92142a0)) = box17503_11_gram305_run24 := by decide +kernel

private theorem box17503_11_gram305_run : box17503_11_gram303_right.bind (run row17503Orientation.signs 32 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a851a89184718387a184a1a081408184a0) = box17503_11_gram305_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a851a89184718387a184a1a081408184a0 box17503_11_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a8 box17503_11_gram305_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a2859184 box17503_11_gram305_run16_eq (box17503_11_gram305_run24_eq)))

def box17503_11_gram305 : Tree 11 := .close 32 0xa94292a142a1a291a981a281a92142a0218021308210321021a99276a285918482a1a9819781a2517251873184a075a851a89184718387a184a1a081408184a0
private theorem box17503_11_gram305_checked : box17503_11_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram305_run (by decide +kernel)

def box17503_11_gram303 : Tree 11 := .split 5 0x408151a050a884a1a081 8 10 (-136994537865101) box17503_11_gram304 box17503_11_gram305
private theorem box17503_11_gram303_checked : box17503_11_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram301_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram303_run box17503_11_gram303_left_eq box17503_11_gram303_right_eq box17503_11_gram304_checked box17503_11_gram305_checked

def box17503_11_gram301 : Tree 11 := .split 4 0xa041408187318031 1 10 (87089276379343) box17503_11_gram302 box17503_11_gram303
private theorem box17503_11_gram301_checked : box17503_11_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram300_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram301_run box17503_11_gram301_left_eq box17503_11_gram301_right_eq box17503_11_gram302_checked box17503_11_gram303_checked

private def box17503_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram300_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_11_gram306_run0 : Option (Grid 11) := box17503_11_gram306_run0Rows.map Grid.ofRows
private theorem box17503_11_gram306_run0_eq : (box17503_11_gram300_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_11_gram306_run0 := by decide +kernel

private theorem box17503_11_gram306_run : box17503_11_gram300_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_11_gram306_run0 :=
  box17503_11_gram306_run0_eq

private def box17503_11_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram306_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram306_left : Option (Grid 11) := box17503_11_gram306_leftRows.map Grid.ofRows
private theorem box17503_11_gram306_left_eq : splitChild? row17503Orientation.signs box17503_11_gram306_run0 0 0 1 10 (87089276379343) false = box17503_11_gram306_left := by decide +kernel

private def box17503_11_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram306_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram306_right : Option (Grid 11) := box17503_11_gram306_rightRows.map Grid.ofRows
private theorem box17503_11_gram306_right_eq : splitChild? row17503Orientation.signs box17503_11_gram306_run0 0 0 1 10 (87089276379343) true = box17503_11_gram306_right := by decide +kernel

private def box17503_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram306_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram307_run0 : Option (Grid 11) := box17503_11_gram307_run0Rows.map Grid.ofRows
private theorem box17503_11_gram307_run0_eq : (box17503_11_gram306_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram307_run0 := by decide +kernel

private theorem box17503_11_gram307_run : box17503_11_gram306_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram307_run0 :=
  box17503_11_gram307_run0_eq

private def box17503_11_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram307_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram307_left : Option (Grid 11) := box17503_11_gram307_leftRows.map Grid.ofRows
private theorem box17503_11_gram307_left_eq : splitChild? row17503Orientation.signs box17503_11_gram307_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram307_left := by decide +kernel

private def box17503_11_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram307_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram307_right : Option (Grid 11) := box17503_11_gram307_rightRows.map Grid.ofRows
private theorem box17503_11_gram307_right_eq : splitChild? row17503Orientation.signs box17503_11_gram307_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram307_right := by decide +kernel

private def box17503_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram307_left.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a5918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram308_run0 : Option (Grid 11) := box17503_11_gram308_run0Rows.map Grid.ofRows
private theorem box17503_11_gram308_run0_eq : (box17503_11_gram307_left.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a5918484a140a1a081)) = box17503_11_gram308_run0 := by decide +kernel

private def box17503_11_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram308_run0.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_11_gram308_run8 : Option (Grid 11) := box17503_11_gram308_run8Rows.map Grid.ofRows
private theorem box17503_11_gram308_run8_eq : (box17503_11_gram308_run0.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a8)) = box17503_11_gram308_run8 := by decide +kernel

private def box17503_11_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram308_run8.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980))).map Grid.toRows)
private def box17503_11_gram308_run16 : Option (Grid 11) := box17503_11_gram308_run16Rows.map Grid.ofRows
private theorem box17503_11_gram308_run16_eq : (box17503_11_gram308_run8.bind (run row17503Orientation.signs 8 0xa42121a042989276a285976292a182a172a121a0a980)) = box17503_11_gram308_run16 := by decide +kernel

private def box17503_11_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram308_run16.bind (run row17503Orientation.signs 3 0xa42121a04298))).map Grid.toRows)
private def box17503_11_gram308_run24 : Option (Grid 11) := box17503_11_gram308_run24Rows.map Grid.ofRows
private theorem box17503_11_gram308_run24_eq : (box17503_11_gram308_run16.bind (run row17503Orientation.signs 3 0xa42121a04298)) = box17503_11_gram308_run24 := by decide +kernel

private theorem box17503_11_gram308_run : box17503_11_gram307_left.bind (run row17503Orientation.signs 27 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a5918484a140a1a081) = box17503_11_gram308_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a5918484a140a1a081 box17503_11_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a8 box17503_11_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa42121a042989276a285976292a182a172a121a0a980 box17503_11_gram308_run16_eq (box17503_11_gram308_run24_eq)))

def box17503_11_gram308 : Tree 11 := .close 27 0xa42121a042989276a285976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a5918484a140a1a081
private theorem box17503_11_gram308_checked : box17503_11_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram307_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram308_run (by decide +kernel)

private def box17503_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram307_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a85183904387a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram309_run0 : Option (Grid 11) := box17503_11_gram309_run0Rows.map Grid.ofRows
private theorem box17503_11_gram309_run0_eq : (box17503_11_gram307_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a85183904387a1438153a8918487a384a1a381a081)) = box17503_11_gram309_run0 := by decide +kernel

private def box17503_11_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram309_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a851839043))).map Grid.toRows)
private def box17503_11_gram309_run8 : Option (Grid 11) := box17503_11_gram309_run8Rows.map Grid.ofRows
private theorem box17503_11_gram309_run8_eq : (box17503_11_gram309_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a851839043)) = box17503_11_gram309_run8 := by decide +kernel

private def box17503_11_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram309_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a285))).map Grid.toRows)
private def box17503_11_gram309_run16 : Option (Grid 11) := box17503_11_gram309_run16Rows.map Grid.ofRows
private theorem box17503_11_gram309_run16_eq : (box17503_11_gram309_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a182a021a0a285)) = box17503_11_gram309_run16 := by decide +kernel

private def box17503_11_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram309_run16.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_11_gram309_run24 : Option (Grid 11) := box17503_11_gram309_run24Rows.map Grid.ofRows
private theorem box17503_11_gram309_run24_eq : (box17503_11_gram309_run16.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_11_gram309_run24 := by decide +kernel

private theorem box17503_11_gram309_run : box17503_11_gram307_right.bind (run row17503Orientation.signs 26 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a85183904387a1438153a8918487a384a1a381a081) = box17503_11_gram309_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a85183904387a1438153a8918487a384a1a381a081 box17503_11_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a851839043 box17503_11_gram309_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a772969276a28592a172a182a021a0a285 box17503_11_gram309_run16_eq (box17503_11_gram309_run24_eq)))

def box17503_11_gram309 : Tree 11 := .close 26 0x219821a772969276a28592a172a182a021a0a28582a0a9809781a251904151a85183904387a1438153a8918487a384a1a381a081
private theorem box17503_11_gram309_checked : box17503_11_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram307_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram309_run (by decide +kernel)

def box17503_11_gram307 : Tree 11 := .split 1 0xa041 8 10 (-136994537865101) box17503_11_gram308 box17503_11_gram309
private theorem box17503_11_gram307_checked : box17503_11_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram306_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram307_run box17503_11_gram307_left_eq box17503_11_gram307_right_eq box17503_11_gram308_checked box17503_11_gram309_checked

private def box17503_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram306_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1))).map Grid.toRows)
private def box17503_11_gram310_run0 : Option (Grid 11) := box17503_11_gram310_run0Rows.map Grid.ofRows
private theorem box17503_11_gram310_run0_eq : (box17503_11_gram306_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1)) = box17503_11_gram310_run0 := by decide +kernel

private theorem box17503_11_gram310_run : box17503_11_gram306_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1) = box17503_11_gram310_run0 :=
  box17503_11_gram310_run0_eq

private def box17503_11_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram310_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram310_left : Option (Grid 11) := box17503_11_gram310_leftRows.map Grid.ofRows
private theorem box17503_11_gram310_left_eq : splitChild? row17503Orientation.signs box17503_11_gram310_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram310_left := by decide +kernel

private def box17503_11_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram310_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram310_right : Option (Grid 11) := box17503_11_gram310_rightRows.map Grid.ofRows
private theorem box17503_11_gram310_right_eq : splitChild? row17503Orientation.signs box17503_11_gram310_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram310_right := by decide +kernel

private def box17503_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram310_left.bind (run row17503Orientation.signs 5 0x904153a891a882a5a285))).map Grid.toRows)
private def box17503_11_gram311_run0 : Option (Grid 11) := box17503_11_gram311_run0Rows.map Grid.ofRows
private theorem box17503_11_gram311_run0_eq : (box17503_11_gram310_left.bind (run row17503Orientation.signs 5 0x904153a891a882a5a285)) = box17503_11_gram311_run0 := by decide +kernel

private theorem box17503_11_gram311_run : box17503_11_gram310_left.bind (run row17503Orientation.signs 5 0x904153a891a882a5a285) = box17503_11_gram311_run0 :=
  box17503_11_gram311_run0_eq

private def box17503_11_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram311_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram311_left : Option (Grid 11) := box17503_11_gram311_leftRows.map Grid.ofRows
private theorem box17503_11_gram311_left_eq : splitChild? row17503Orientation.signs box17503_11_gram311_run0 0 0 1 8 (138831440114157) false = box17503_11_gram311_left := by decide +kernel

private def box17503_11_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram311_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram311_right : Option (Grid 11) := box17503_11_gram311_rightRows.map Grid.ofRows
private theorem box17503_11_gram311_right_eq : splitChild? row17503Orientation.signs box17503_11_gram311_run0 0 0 1 8 (138831440114157) true = box17503_11_gram311_right := by decide +kernel

private def box17503_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram311_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a891845183908384a19381a0818031))).map Grid.toRows)
private def box17503_11_gram312_run0 : Option (Grid 11) := box17503_11_gram312_run0Rows.map Grid.ofRows
private theorem box17503_11_gram312_run0_eq : (box17503_11_gram311_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a891845183908384a19381a0818031)) = box17503_11_gram312_run0 := by decide +kernel

private def box17503_11_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram312_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8))).map Grid.toRows)
private def box17503_11_gram312_run8 : Option (Grid 11) := box17503_11_gram312_run8Rows.map Grid.ofRows
private theorem box17503_11_gram312_run8_eq : (box17503_11_gram312_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8)) = box17503_11_gram312_run8 := by decide +kernel

private def box17503_11_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram312_run8.bind (run row17503Orientation.signs 6 0x21a921a772969276a28597a1))).map Grid.toRows)
private def box17503_11_gram312_run16 : Option (Grid 11) := box17503_11_gram312_run16Rows.map Grid.ofRows
private theorem box17503_11_gram312_run16_eq : (box17503_11_gram312_run8.bind (run row17503Orientation.signs 6 0x21a921a772969276a28597a1)) = box17503_11_gram312_run16 := by decide +kernel

private theorem box17503_11_gram312_run : box17503_11_gram311_left.bind (run row17503Orientation.signs 22 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a891845183908384a19381a0818031) = box17503_11_gram312_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a891845183908384a19381a0818031 box17503_11_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8 box17503_11_gram312_run8_eq (box17503_11_gram312_run16_eq))

def box17503_11_gram312 : Tree 11 := .close 22 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a891845183908384a19381a0818031
private theorem box17503_11_gram312_checked : box17503_11_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram311_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram312_run (by decide +kernel)

private def box17503_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram311_right.bind (run row17503Orientation.signs 8 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a285908182a0918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram313_run0 : Option (Grid 11) := box17503_11_gram313_run0Rows.map Grid.ofRows
private theorem box17503_11_gram313_run0_eq : (box17503_11_gram311_right.bind (run row17503Orientation.signs 8 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a285908182a0918484a190a1a981a381a0818031)) = box17503_11_gram313_run0 := by decide +kernel

private def box17503_11_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram313_run0.bind (run row17503Orientation.signs 8 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a2859081))).map Grid.toRows)
private def box17503_11_gram313_run8 : Option (Grid 11) := box17503_11_gram313_run8Rows.map Grid.ofRows
private theorem box17503_11_gram313_run8_eq : (box17503_11_gram313_run0.bind (run row17503Orientation.signs 8 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a2859081)) = box17503_11_gram313_run8 := by decide +kernel

private def box17503_11_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram313_run8.bind (run row17503Orientation.signs 7 0xa852a271823132a721a77296a285))).map Grid.toRows)
private def box17503_11_gram313_run16 : Option (Grid 11) := box17503_11_gram313_run16Rows.map Grid.ofRows
private theorem box17503_11_gram313_run16_eq : (box17503_11_gram313_run8.bind (run row17503Orientation.signs 7 0xa852a271823132a721a77296a285)) = box17503_11_gram313_run16 := by decide +kernel

private theorem box17503_11_gram313_run : box17503_11_gram311_right.bind (run row17503Orientation.signs 23 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a285908182a0918484a190a1a981a381a0818031) = box17503_11_gram313_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a285908182a0918484a190a1a981a381a0818031 box17503_11_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a2859081 box17503_11_gram313_run8_eq (box17503_11_gram313_run16_eq))

def box17503_11_gram313 : Tree 11 := .close 23 0xa852a271823132a721a77296a28597a192a172a182a021a0a980a285908182a0918484a190a1a981a381a0818031
private theorem box17503_11_gram313_checked : box17503_11_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram313_run (by decide +kernel)

def box17503_11_gram311 : Tree 11 := .split 5 0x904153a891a882a5a285 1 8 (138831440114157) box17503_11_gram312 box17503_11_gram313
private theorem box17503_11_gram311_checked : box17503_11_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram310_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram311_run box17503_11_gram311_left_eq box17503_11_gram311_right_eq box17503_11_gram312_checked box17503_11_gram313_checked

private def box17503_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram310_right.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0a251904151a8512050a884a140a1a081))).map Grid.toRows)
private def box17503_11_gram314_run0 : Option (Grid 11) := box17503_11_gram314_run0Rows.map Grid.ofRows
private theorem box17503_11_gram314_run0_eq : (box17503_11_gram310_right.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0a251904151a8512050a884a140a1a081)) = box17503_11_gram314_run0 := by decide +kernel

private def box17503_11_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram314_run0.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0))).map Grid.toRows)
private def box17503_11_gram314_run8 : Option (Grid 11) := box17503_11_gram314_run8Rows.map Grid.ofRows
private theorem box17503_11_gram314_run8_eq : (box17503_11_gram314_run0.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0)) = box17503_11_gram314_run8 := by decide +kernel

private def box17503_11_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram314_run8.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a1))).map Grid.toRows)
private def box17503_11_gram314_run16 : Option (Grid 11) := box17503_11_gram314_run16Rows.map Grid.ofRows
private theorem box17503_11_gram314_run16_eq : (box17503_11_gram314_run8.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a190a1a9414298927691a272a1)) = box17503_11_gram314_run16 := by decide +kernel

private def box17503_11_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram314_run16.bind (run row17503Orientation.signs 4 0x809490a29052a942))).map Grid.toRows)
private def box17503_11_gram314_run24 : Option (Grid 11) := box17503_11_gram314_run24Rows.map Grid.ofRows
private theorem box17503_11_gram314_run24_eq : (box17503_11_gram314_run16.bind (run row17503Orientation.signs 4 0x809490a29052a942)) = box17503_11_gram314_run24 := by decide +kernel

private theorem box17503_11_gram314_run : box17503_11_gram310_right.bind (run row17503Orientation.signs 28 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0a251904151a8512050a884a140a1a081) = box17503_11_gram314_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0a251904151a8512050a884a140a1a081 box17503_11_gram314_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0 box17503_11_gram314_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29052a94292a142a190a1a9414298927691a272a1 box17503_11_gram314_run16_eq (box17503_11_gram314_run24_eq)))

def box17503_11_gram314 : Tree 11 := .close 28 0x809490a29052a94292a142a190a1a9414298927691a272a121a0a980a285a08282a042a0a28582a0a251904151a8512050a884a140a1a081
private theorem box17503_11_gram314_checked : box17503_11_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram310_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram314_run (by decide +kernel)

def box17503_11_gram310 : Tree 11 := .split 4 0xa041408191a484a1 8 10 (-136994537865101) box17503_11_gram311 box17503_11_gram314
private theorem box17503_11_gram310_checked : box17503_11_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram306_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram310_run box17503_11_gram310_left_eq box17503_11_gram310_right_eq box17503_11_gram311_checked box17503_11_gram314_checked

def box17503_11_gram306 : Tree 11 := .split 3 0x408184a18031 1 10 (87089276379343) box17503_11_gram307 box17503_11_gram310
private theorem box17503_11_gram306_checked : box17503_11_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram300_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram306_run box17503_11_gram306_left_eq box17503_11_gram306_right_eq box17503_11_gram307_checked box17503_11_gram310_checked

def box17503_11_gram300 : Tree 11 := .split 1 0x82a5 1 8 (126722505192529) box17503_11_gram301 box17503_11_gram306
private theorem box17503_11_gram300_checked : box17503_11_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram300_run box17503_11_gram300_left_eq box17503_11_gram300_right_eq box17503_11_gram301_checked box17503_11_gram306_checked

private def box17503_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram299_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram315_run0 : Option (Grid 11) := box17503_11_gram315_run0Rows.map Grid.ofRows
private theorem box17503_11_gram315_run0_eq : (box17503_11_gram299_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram315_run0 := by decide +kernel

private theorem box17503_11_gram315_run : box17503_11_gram299_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram315_run0 :=
  box17503_11_gram315_run0_eq

private def box17503_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram315_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram315_left : Option (Grid 11) := box17503_11_gram315_leftRows.map Grid.ofRows
private theorem box17503_11_gram315_left_eq : splitChild? row17503Orientation.signs box17503_11_gram315_run0 0 0 1 8 (126722505192529) false = box17503_11_gram315_left := by decide +kernel

private def box17503_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram315_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram315_right : Option (Grid 11) := box17503_11_gram315_rightRows.map Grid.ofRows
private theorem box17503_11_gram315_right_eq : splitChild? row17503Orientation.signs box17503_11_gram315_run0 0 0 1 8 (126722505192529) true = box17503_11_gram315_right := by decide +kernel

private def box17503_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram315_left.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183a07353a870a884a1a381a08187318031))).map Grid.toRows)
private def box17503_11_gram316_run0 : Option (Grid 11) := box17503_11_gram316_run0Rows.map Grid.ofRows
private theorem box17503_11_gram316_run0_eq : (box17503_11_gram315_left.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183a07353a870a884a1a381a08187318031)) = box17503_11_gram316_run0 := by decide +kernel

private def box17503_11_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram316_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183))).map Grid.toRows)
private def box17503_11_gram316_run8 : Option (Grid 11) := box17503_11_gram316_run8Rows.map Grid.ofRows
private theorem box17503_11_gram316_run8_eq : (box17503_11_gram316_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183)) = box17503_11_gram316_run8 := by decide +kernel

private def box17503_11_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram316_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a285))).map Grid.toRows)
private def box17503_11_gram316_run16 : Option (Grid 11) := box17503_11_gram316_run16Rows.map Grid.ofRows
private theorem box17503_11_gram316_run16_eq : (box17503_11_gram316_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a285)) = box17503_11_gram316_run16 := by decide +kernel

private def box17503_11_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram316_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0))).map Grid.toRows)
private def box17503_11_gram316_run24 : Option (Grid 11) := box17503_11_gram316_run24Rows.map Grid.ofRows
private theorem box17503_11_gram316_run24_eq : (box17503_11_gram316_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0)) = box17503_11_gram316_run24 := by decide +kernel

private def box17503_11_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram316_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a285))).map Grid.toRows)
private def box17503_11_gram316_run32 : Option (Grid 11) := box17503_11_gram316_run32Rows.map Grid.ofRows
private theorem box17503_11_gram316_run32_eq : (box17503_11_gram316_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a285)) = box17503_11_gram316_run32 := by decide +kernel

private def box17503_11_gram316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram316_run32.bind (run row17503Orientation.signs 6 0x809490a2905292a184a021a0))).map Grid.toRows)
private def box17503_11_gram316_run40 : Option (Grid 11) := box17503_11_gram316_run40Rows.map Grid.ofRows
private theorem box17503_11_gram316_run40_eq : (box17503_11_gram316_run32.bind (run row17503Orientation.signs 6 0x809490a2905292a184a021a0)) = box17503_11_gram316_run40 := by decide +kernel

private theorem box17503_11_gram316_run : box17503_11_gram315_left.bind (run row17503Orientation.signs 46 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183a07353a870a884a1a381a08187318031) = box17503_11_gram316_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183a07353a870a884a1a381a08187318031 box17503_11_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183 box17503_11_gram316_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a285 box17503_11_gram316_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0 box17503_11_gram316_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a285 box17503_11_gram316_run32_eq (box17503_11_gram316_run40_eq)))))

def box17503_11_gram316 : Tree 11 := .close 46 0x809490a2905292a184a021a0a98050a8a087927687a172a187a5a28575a182a075a250a272a121a0a28582a0a2854081904182a0a285918482a1a28582a184a0a28582a14081a25151a85183a07353a870a884a1a381a08187318031
private theorem box17503_11_gram316_checked : box17503_11_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram315_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram316_run (by decide +kernel)

private def box17503_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram315_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram317_run0 : Option (Grid 11) := box17503_11_gram317_run0Rows.map Grid.ofRows
private theorem box17503_11_gram317_run0_eq : (box17503_11_gram315_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram317_run0 := by decide +kernel

private theorem box17503_11_gram317_run : box17503_11_gram315_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram317_run0 :=
  box17503_11_gram317_run0_eq

private def box17503_11_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram317_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram317_left : Option (Grid 11) := box17503_11_gram317_leftRows.map Grid.ofRows
private theorem box17503_11_gram317_left_eq : splitChild? row17503Orientation.signs box17503_11_gram317_run0 0 0 1 10 (87089276379343) false = box17503_11_gram317_left := by decide +kernel

private def box17503_11_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram317_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram317_right : Option (Grid 11) := box17503_11_gram317_rightRows.map Grid.ofRows
private theorem box17503_11_gram317_right_eq : splitChild? row17503Orientation.signs box17503_11_gram317_run0 0 0 1 10 (87089276379343) true = box17503_11_gram317_right := by decide +kernel

private def box17503_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram317_left.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a1408151a075a851a850a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram318_run0 : Option (Grid 11) := box17503_11_gram318_run0Rows.map Grid.ofRows
private theorem box17503_11_gram318_run0_eq : (box17503_11_gram317_left.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a1408151a075a851a850a887a384a1a381a081)) = box17503_11_gram318_run0 := by decide +kernel

private def box17503_11_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram318_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a14081))).map Grid.toRows)
private def box17503_11_gram318_run8 : Option (Grid 11) := box17503_11_gram318_run8Rows.map Grid.ofRows
private theorem box17503_11_gram318_run8_eq : (box17503_11_gram318_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a14081)) = box17503_11_gram318_run8 := by decide +kernel

private def box17503_11_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram318_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a0))).map Grid.toRows)
private def box17503_11_gram318_run16 : Option (Grid 11) := box17503_11_gram318_run16Rows.map Grid.ofRows
private theorem box17503_11_gram318_run16_eq : (box17503_11_gram318_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a0)) = box17503_11_gram318_run16 := by decide +kernel

private def box17503_11_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram318_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a197814381))).map Grid.toRows)
private def box17503_11_gram318_run24 : Option (Grid 11) := box17503_11_gram318_run24Rows.map Grid.ofRows
private theorem box17503_11_gram318_run24_eq : (box17503_11_gram318_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a197814381)) = box17503_11_gram318_run24 := by decide +kernel

private def box17503_11_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram318_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a9))).map Grid.toRows)
private def box17503_11_gram318_run32 : Option (Grid 11) := box17503_11_gram318_run32Rows.map Grid.ofRows
private theorem box17503_11_gram318_run32_eq : (box17503_11_gram318_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a9)) = box17503_11_gram318_run32 := by decide +kernel

private def box17503_11_gram318_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram318_run32.bind (run row17503Orientation.signs 7 0x429842a772969276a28572859243))).map Grid.toRows)
private def box17503_11_gram318_run40 : Option (Grid 11) := box17503_11_gram318_run40Rows.map Grid.ofRows
private theorem box17503_11_gram318_run40_eq : (box17503_11_gram318_run32.bind (run row17503Orientation.signs 7 0x429842a772969276a28572859243)) = box17503_11_gram318_run40 := by decide +kernel

private theorem box17503_11_gram318_run : box17503_11_gram317_left.bind (run row17503Orientation.signs 47 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a1408151a075a851a850a887a384a1a381a081) = box17503_11_gram318_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a1408151a075a851a850a887a384a1a381a081 box17503_11_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a14081 box17503_11_gram318_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a0 box17503_11_gram318_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a197814381 box17503_11_gram318_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a9 box17503_11_gram318_run32_eq (box17503_11_gram318_run40_eq)))))

def box17503_11_gram318 : Tree 11 := .close 47 0x429842a772969276a2857285924392a142a1938182a042a021a0321021a942989276a2857285a97475a19781438182a05187918475a174a17481a25184a051a85187a0877183708387a175a1408151a075a851a850a887a384a1a381a081
private theorem box17503_11_gram318_checked : box17503_11_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram317_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram318_run (by decide +kernel)

private def box17503_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram317_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_11_gram319_run0 : Option (Grid 11) := box17503_11_gram319_run0Rows.map Grid.ofRows
private theorem box17503_11_gram319_run0_eq : (box17503_11_gram317_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_11_gram319_run0 := by decide +kernel

private theorem box17503_11_gram319_run : box17503_11_gram317_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_11_gram319_run0 :=
  box17503_11_gram319_run0_eq

private def box17503_11_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram319_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram319_left : Option (Grid 11) := box17503_11_gram319_leftRows.map Grid.ofRows
private theorem box17503_11_gram319_left_eq : splitChild? row17503Orientation.signs box17503_11_gram319_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram319_left := by decide +kernel

private def box17503_11_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram319_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram319_right : Option (Grid 11) := box17503_11_gram319_rightRows.map Grid.ofRows
private theorem box17503_11_gram319_right_eq : splitChild? row17503Orientation.signs box17503_11_gram319_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram319_right := by decide +kernel

private def box17503_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram319_left.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0918487a1a25184a051a887a3a381a081))).map Grid.toRows)
private def box17503_11_gram320_run0 : Option (Grid 11) := box17503_11_gram320_run0Rows.map Grid.ofRows
private theorem box17503_11_gram320_run0_eq : (box17503_11_gram319_left.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0918487a1a25184a051a887a3a381a081)) = box17503_11_gram320_run0 := by decide +kernel

private def box17503_11_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram320_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0))).map Grid.toRows)
private def box17503_11_gram320_run8 : Option (Grid 11) := box17503_11_gram320_run8Rows.map Grid.ofRows
private theorem box17503_11_gram320_run8_eq : (box17503_11_gram320_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0)) = box17503_11_gram320_run8 := by decide +kernel

private def box17503_11_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram320_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a1))).map Grid.toRows)
private def box17503_11_gram320_run16 : Option (Grid 11) := box17503_11_gram320_run16Rows.map Grid.ofRows
private theorem box17503_11_gram320_run16_eq : (box17503_11_gram320_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a28592a172a1)) = box17503_11_gram320_run16 := by decide +kernel

private theorem box17503_11_gram320_run : box17503_11_gram319_left.bind (run row17503Orientation.signs 24 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0918487a1a25184a051a887a3a381a081) = box17503_11_gram320_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0918487a1a25184a051a887a3a381a081 box17503_11_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0 box17503_11_gram320_run8_eq (box17503_11_gram320_run16_eq))

def box17503_11_gram320 : Tree 11 := .close 24 0xa24121a021a942989276a28592a172a182a042a021a0a980a2859781904182a0918487a1a25184a051a887a3a381a081
private theorem box17503_11_gram320_checked : box17503_11_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram319_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram320_run (by decide +kernel)

private def box17503_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram319_right.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram321_run0 : Option (Grid 11) := box17503_11_gram321_run0Rows.map Grid.ofRows
private theorem box17503_11_gram321_run0_eq : (box17503_11_gram319_right.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a14081a25184a051a887a384a1a381a081)) = box17503_11_gram321_run0 := by decide +kernel

private def box17503_11_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram321_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a1))).map Grid.toRows)
private def box17503_11_gram321_run8 : Option (Grid 11) := box17503_11_gram321_run8Rows.map Grid.ofRows
private theorem box17503_11_gram321_run8_eq : (box17503_11_gram321_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a1)) = box17503_11_gram321_run8 := by decide +kernel

private def box17503_11_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram321_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981))).map Grid.toRows)
private def box17503_11_gram321_run16 : Option (Grid 11) := box17503_11_gram321_run16Rows.map Grid.ofRows
private theorem box17503_11_gram321_run16_eq : (box17503_11_gram321_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a2857285918475a1a981)) = box17503_11_gram321_run16 := by decide +kernel

private def box17503_11_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram321_run16.bind (run row17503Orientation.signs 4 0xa291a251a92121a0))).map Grid.toRows)
private def box17503_11_gram321_run24 : Option (Grid 11) := box17503_11_gram321_run24Rows.map Grid.ofRows
private theorem box17503_11_gram321_run24_eq : (box17503_11_gram321_run16.bind (run row17503Orientation.signs 4 0xa291a251a92121a0)) = box17503_11_gram321_run24 := by decide +kernel

private theorem box17503_11_gram321_run : box17503_11_gram319_right.bind (run row17503Orientation.signs 28 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a14081a25184a051a887a384a1a381a081) = box17503_11_gram321_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a14081a25184a051a887a384a1a381a081 box17503_11_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a1 box17503_11_gram321_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a251a92121a0512021a99276a2857285918475a1a981 box17503_11_gram321_run16_eq (box17503_11_gram321_run24_eq)))

def box17503_11_gram321 : Tree 11 := .close 28 0xa291a251a92121a0512021a99276a2857285918475a1a981978184a082a050a8a0879184708387a14081a25184a051a887a384a1a381a081
private theorem box17503_11_gram321_checked : box17503_11_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram319_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram321_run (by decide +kernel)

def box17503_11_gram319 : Tree 11 := .split 3 0x408151a484a1 8 10 (-112041907122223) box17503_11_gram320 box17503_11_gram321
private theorem box17503_11_gram319_checked : box17503_11_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram319_run box17503_11_gram319_left_eq box17503_11_gram319_right_eq box17503_11_gram320_checked box17503_11_gram321_checked

def box17503_11_gram317 : Tree 11 := .split 1 0x8031 1 10 (87089276379343) box17503_11_gram318 box17503_11_gram319
private theorem box17503_11_gram317_checked : box17503_11_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram315_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram317_run box17503_11_gram317_left_eq box17503_11_gram317_right_eq box17503_11_gram318_checked box17503_11_gram319_checked

def box17503_11_gram315 : Tree 11 := .split 3 0xa041408184a1 1 8 (126722505192529) box17503_11_gram316 box17503_11_gram317
private theorem box17503_11_gram315_checked : box17503_11_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram315_run box17503_11_gram315_left_eq box17503_11_gram315_right_eq box17503_11_gram316_checked box17503_11_gram317_checked

def box17503_11_gram299 : Tree 11 := .split 1 0xa371 8 10 (-124518222493662) box17503_11_gram300 box17503_11_gram315
private theorem box17503_11_gram299_checked : box17503_11_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram287_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram299_run box17503_11_gram299_left_eq box17503_11_gram299_right_eq box17503_11_gram300_checked box17503_11_gram315_checked

def box17503_11_gram287 : Tree 11 := .split 0 0x0 1 10 (74612961007904) box17503_11_gram288 box17503_11_gram299
theorem box17503_11_gram287_checked : box17503_11_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram286_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram287_run box17503_11_gram287_left_eq box17503_11_gram287_right_eq box17503_11_gram288_checked box17503_11_gram299_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

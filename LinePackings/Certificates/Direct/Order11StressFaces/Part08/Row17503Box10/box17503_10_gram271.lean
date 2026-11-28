module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram271_run : box17503_10_gram270_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram270_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram270_left

private def box17503_10_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram270_left 0 0 1 10 (73693011649733) false).map Grid.toRows)
private def box17503_10_gram271_left : Option (Grid 11) := box17503_10_gram271_leftRows.map Grid.ofRows
private theorem box17503_10_gram271_left_eq : splitChild? row17503Orientation.signs box17503_10_gram270_left 0 0 1 10 (73693011649733) false = box17503_10_gram271_left := by decide +kernel

private def box17503_10_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram270_left 0 0 1 10 (73693011649733) true).map Grid.toRows)
private def box17503_10_gram271_right : Option (Grid 11) := box17503_10_gram271_rightRows.map Grid.ofRows
private theorem box17503_10_gram271_right_eq : splitChild? row17503Orientation.signs box17503_10_gram270_left 0 0 1 10 (73693011649733) true = box17503_10_gram271_right := by decide +kernel

private def box17503_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram271_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram272_run0 : Option (Grid 11) := box17503_10_gram272_run0Rows.map Grid.ofRows
private theorem box17503_10_gram272_run0_eq : (box17503_10_gram271_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram272_run0 := by decide +kernel

private theorem box17503_10_gram272_run : box17503_10_gram271_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram272_run0 :=
  box17503_10_gram272_run0_eq

private def box17503_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram272_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram272_left : Option (Grid 11) := box17503_10_gram272_leftRows.map Grid.ofRows
private theorem box17503_10_gram272_left_eq : splitChild? row17503Orientation.signs box17503_10_gram272_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram272_left := by decide +kernel

private def box17503_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram272_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram272_right : Option (Grid 11) := box17503_10_gram272_rightRows.map Grid.ofRows
private theorem box17503_10_gram272_right_eq : splitChild? row17503Orientation.signs box17503_10_gram272_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram272_right := by decide +kernel

private def box17503_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram272_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285))).map Grid.toRows)
private def box17503_10_gram273_run0 : Option (Grid 11) := box17503_10_gram273_run0Rows.map Grid.ofRows
private theorem box17503_10_gram273_run0_eq : (box17503_10_gram272_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285)) = box17503_10_gram273_run0 := by decide +kernel

private theorem box17503_10_gram273_run : box17503_10_gram272_left.bind (run row17503Orientation.signs 4 0x75a853a882a5a285) = box17503_10_gram273_run0 :=
  box17503_10_gram273_run0_eq

private def box17503_10_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram273_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram273_left : Option (Grid 11) := box17503_10_gram273_leftRows.map Grid.ofRows
private theorem box17503_10_gram273_left_eq : splitChild? row17503Orientation.signs box17503_10_gram273_run0 0 0 1 8 (126034387028458) false = box17503_10_gram273_left := by decide +kernel

private def box17503_10_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram273_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram273_right : Option (Grid 11) := box17503_10_gram273_rightRows.map Grid.ofRows
private theorem box17503_10_gram273_right_eq : splitChild? row17503Orientation.signs box17503_10_gram273_run0 0 0 1 8 (126034387028458) true = box17503_10_gram273_right := by decide +kernel

private def box17503_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram273_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a851a887a3518350a2a381a08187318031))).map Grid.toRows)
private def box17503_10_gram274_run0 : Option (Grid 11) := box17503_10_gram274_run0Rows.map Grid.ofRows
private theorem box17503_10_gram274_run0_eq : (box17503_10_gram273_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a851a887a3518350a2a381a08187318031)) = box17503_10_gram274_run0 := by decide +kernel

private def box17503_10_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram274_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a8))).map Grid.toRows)
private def box17503_10_gram274_run8 : Option (Grid 11) := box17503_10_gram274_run8Rows.map Grid.ofRows
private theorem box17503_10_gram274_run8_eq : (box17503_10_gram274_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a8)) = box17503_10_gram274_run8 := by decide +kernel

private def box17503_10_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram274_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a8))).map Grid.toRows)
private def box17503_10_gram274_run16 : Option (Grid 11) := box17503_10_gram274_run16Rows.map Grid.ofRows
private theorem box17503_10_gram274_run16_eq : (box17503_10_gram274_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a8)) = box17503_10_gram274_run16 := by decide +kernel

private def box17503_10_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram274_run16.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a285728575a1))).map Grid.toRows)
private def box17503_10_gram274_run24 : Option (Grid 11) := box17503_10_gram274_run24Rows.map Grid.ofRows
private theorem box17503_10_gram274_run24_eq : (box17503_10_gram274_run16.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a285728575a1)) = box17503_10_gram274_run24 := by decide +kernel

private theorem box17503_10_gram274_run : box17503_10_gram273_left.bind (run row17503Orientation.signs 31 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a851a887a3518350a2a381a08187318031) = box17503_10_gram274_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a851a887a3518350a2a381a08187318031 box17503_10_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a8 box17503_10_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a8 box17503_10_gram274_run16_eq (box17503_10_gram274_run24_eq)))

def box17503_10_gram274 : Tree 11 := .close 31 0xa21021a9a0879276a285728575a182a19781a25187317031a980215050a85187a0877183708387a175a1904175a851a887a3518350a2a381a08187318031
private theorem box17503_10_gram274_checked : box17503_10_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram273_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram274_run (by decide +kernel)

private def box17503_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram273_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_10_gram275_run0 : Option (Grid 11) := box17503_10_gram275_run0Rows.map Grid.ofRows
private theorem box17503_10_gram275_run0_eq : (box17503_10_gram273_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_10_gram275_run0 := by decide +kernel

private theorem box17503_10_gram275_run : box17503_10_gram273_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_10_gram275_run0 :=
  box17503_10_gram275_run0_eq

private def box17503_10_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram275_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram275_left : Option (Grid 11) := box17503_10_gram275_leftRows.map Grid.ofRows
private theorem box17503_10_gram275_left_eq : splitChild? row17503Orientation.signs box17503_10_gram275_run0 0 0 1 10 (61167687849076) false = box17503_10_gram275_left := by decide +kernel

private def box17503_10_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram275_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram275_right : Option (Grid 11) := box17503_10_gram275_rightRows.map Grid.ofRows
private theorem box17503_10_gram275_right_eq : splitChild? row17503Orientation.signs box17503_10_gram275_run0 0 0 1 10 (61167687849076) true = box17503_10_gram275_right := by decide +kernel

private def box17503_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram275_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a25151a85187918487a375a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram276_run0 : Option (Grid 11) := box17503_10_gram276_run0Rows.map Grid.ofRows
private theorem box17503_10_gram276_run0_eq : (box17503_10_gram275_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a25151a85187918487a375a184a1a381a081)) = box17503_10_gram276_run0 := by decide +kernel

private def box17503_10_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram276_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a251))).map Grid.toRows)
private def box17503_10_gram276_run8 : Option (Grid 11) := box17503_10_gram276_run8Rows.map Grid.ofRows
private theorem box17503_10_gram276_run8_eq : (box17503_10_gram276_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a251)) = box17503_10_gram276_run8 := by decide +kernel

private def box17503_10_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram276_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187))).map Grid.toRows)
private def box17503_10_gram276_run16 : Option (Grid 11) := box17503_10_gram276_run16Rows.map Grid.ofRows
private theorem box17503_10_gram276_run16_eq : (box17503_10_gram276_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187)) = box17503_10_gram276_run16 := by decide +kernel

private def box17503_10_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram276_run16.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285))).map Grid.toRows)
private def box17503_10_gram276_run24 : Option (Grid 11) := box17503_10_gram276_run24Rows.map Grid.ofRows
private theorem box17503_10_gram276_run24_eq : (box17503_10_gram276_run16.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285)) = box17503_10_gram276_run24 := by decide +kernel

private def box17503_10_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram276_run24.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_10_gram276_run32 : Option (Grid 11) := box17503_10_gram276_run32Rows.map Grid.ofRows
private theorem box17503_10_gram276_run32_eq : (box17503_10_gram276_run24.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_10_gram276_run32 := by decide +kernel

private theorem box17503_10_gram276_run : box17503_10_gram275_left.bind (run row17503Orientation.signs 33 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a25151a85187918487a375a184a1a381a081) = box17503_10_gram276_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a25151a85187918487a375a184a1a381a081 box17503_10_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a251 box17503_10_gram276_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187 box17503_10_gram276_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a251a92121a0512021a950879276a285 box17503_10_gram276_run24_eq (box17503_10_gram276_run32_eq))))

def box17503_10_gram276 : Tree 11 := .close 33 0x92a1a251a92121a0512021a950879276a2857285a97475a174a19781748182a05187a087a2857183708387a175a182a1a25151a85187918487a375a184a1a381a081
private theorem box17503_10_gram276_checked : box17503_10_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram276_run (by decide +kernel)

private def box17503_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram275_right.bind (run row17503Orientation.signs 8 0xa251518775a1518775a1904151a8518787a187a3a381a081a371))).map Grid.toRows)
private def box17503_10_gram277_run0 : Option (Grid 11) := box17503_10_gram277_run0Rows.map Grid.ofRows
private theorem box17503_10_gram277_run0_eq : (box17503_10_gram275_right.bind (run row17503Orientation.signs 8 0xa251518775a1518775a1904151a8518787a187a3a381a081a371)) = box17503_10_gram277_run0 := by decide +kernel

private def box17503_10_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram277_run0.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1))).map Grid.toRows)
private def box17503_10_gram277_run8 : Option (Grid 11) := box17503_10_gram277_run8Rows.map Grid.ofRows
private theorem box17503_10_gram277_run8_eq : (box17503_10_gram277_run0.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1)) = box17503_10_gram277_run8 := by decide +kernel

private theorem box17503_10_gram277_run : box17503_10_gram275_right.bind (run row17503Orientation.signs 13 0xa251518775a1518775a1904151a8518787a187a3a381a081a371) = box17503_10_gram277_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251518775a1518775a1904151a8518787a187a3a381a081a371 box17503_10_gram277_run0_eq (box17503_10_gram277_run8_eq)

private def box17503_10_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram277_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram277_left : Option (Grid 11) := box17503_10_gram277_leftRows.map Grid.ofRows
private theorem box17503_10_gram277_left_eq : splitChild? row17503Orientation.signs box17503_10_gram277_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram277_left := by decide +kernel

private def box17503_10_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram277_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram277_right : Option (Grid 11) := box17503_10_gram277_rightRows.map Grid.ofRows
private theorem box17503_10_gram277_right_eq : splitChild? row17503Orientation.signs box17503_10_gram277_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram277_right := by decide +kernel

private def box17503_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram277_left.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a84298927672a5a28597a154a1978182a0a98082a5918484a1a081))).map Grid.toRows)
private def box17503_10_gram278_run0 : Option (Grid 11) := box17503_10_gram278_run0Rows.map Grid.ofRows
private theorem box17503_10_gram278_run0_eq : (box17503_10_gram277_left.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a84298927672a5a28597a154a1978182a0a98082a5918484a1a081)) = box17503_10_gram278_run0 := by decide +kernel

private def box17503_10_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram278_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a84298927672a5a28597a1))).map Grid.toRows)
private def box17503_10_gram278_run8 : Option (Grid 11) := box17503_10_gram278_run8Rows.map Grid.ofRows
private theorem box17503_10_gram278_run8_eq : (box17503_10_gram278_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a84298927672a5a28597a1)) = box17503_10_gram278_run8 := by decide +kernel

private def box17503_10_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram278_run8.bind (run row17503Orientation.signs 5 0xa94242a14251a9212130))).map Grid.toRows)
private def box17503_10_gram278_run16 : Option (Grid 11) := box17503_10_gram278_run16Rows.map Grid.ofRows
private theorem box17503_10_gram278_run16_eq : (box17503_10_gram278_run8.bind (run row17503Orientation.signs 5 0xa94242a14251a9212130)) = box17503_10_gram278_run16 := by decide +kernel

private theorem box17503_10_gram278_run : box17503_10_gram277_left.bind (run row17503Orientation.signs 21 0xa94242a14251a9212130321021a932a84298927672a5a28597a154a1978182a0a98082a5918484a1a081) = box17503_10_gram278_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa94242a14251a9212130321021a932a84298927672a5a28597a154a1978182a0a98082a5918484a1a081 box17503_10_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa94242a14251a9212130321021a932a84298927672a5a28597a1 box17503_10_gram278_run8_eq (box17503_10_gram278_run16_eq))

def box17503_10_gram278 : Tree 11 := .close 21 0xa94242a14251a9212130321021a932a84298927672a5a28597a154a1978182a0a98082a5918484a1a081
private theorem box17503_10_gram278_checked : box17503_10_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram277_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram278_run (by decide +kernel)

private def box17503_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram277_right.bind (run row17503Orientation.signs 8 0x92767285976292a172a1a981978182a021a0a285918487a184a182a0))).map Grid.toRows)
private def box17503_10_gram279_run0 : Option (Grid 11) := box17503_10_gram279_run0Rows.map Grid.ofRows
private theorem box17503_10_gram279_run0_eq : (box17503_10_gram277_right.bind (run row17503Orientation.signs 8 0x92767285976292a172a1a981978182a021a0a285918487a184a182a0)) = box17503_10_gram279_run0 := by decide +kernel

private def box17503_10_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram279_run0.bind (run row17503Orientation.signs 6 0x92767285976292a172a1a981))).map Grid.toRows)
private def box17503_10_gram279_run8 : Option (Grid 11) := box17503_10_gram279_run8Rows.map Grid.ofRows
private theorem box17503_10_gram279_run8_eq : (box17503_10_gram279_run0.bind (run row17503Orientation.signs 6 0x92767285976292a172a1a981)) = box17503_10_gram279_run8 := by decide +kernel

private theorem box17503_10_gram279_run : box17503_10_gram277_right.bind (run row17503Orientation.signs 14 0x92767285976292a172a1a981978182a021a0a285918487a184a182a0) = box17503_10_gram279_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x92767285976292a172a1a981978182a021a0a285918487a184a182a0 box17503_10_gram279_run0_eq (box17503_10_gram279_run8_eq)

def box17503_10_gram279 : Tree 11 := .close 14 0x92767285976292a172a1a981978182a021a0a285918487a184a182a0
private theorem box17503_10_gram279_checked : box17503_10_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram279_run (by decide +kernel)

def box17503_10_gram277 : Tree 11 := .split 13 0xa251518775a1518775a1904151a8518787a187a3a381a081a371 8 10 (-136319630653018) box17503_10_gram278 box17503_10_gram279
private theorem box17503_10_gram277_checked : box17503_10_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram277_run box17503_10_gram277_left_eq box17503_10_gram277_right_eq box17503_10_gram278_checked box17503_10_gram279_checked

def box17503_10_gram275 : Tree 11 := .split 2 0x51838031 1 10 (61167687849076) box17503_10_gram276 box17503_10_gram277
private theorem box17503_10_gram275_checked : box17503_10_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram275_run box17503_10_gram275_left_eq box17503_10_gram275_right_eq box17503_10_gram276_checked box17503_10_gram277_checked

def box17503_10_gram273 : Tree 11 := .split 4 0x75a853a882a5a285 1 8 (126034387028458) box17503_10_gram274 box17503_10_gram275
private theorem box17503_10_gram273_checked : box17503_10_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram272_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram273_run box17503_10_gram273_left_eq box17503_10_gram273_right_eq box17503_10_gram274_checked box17503_10_gram275_checked

private def box17503_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram272_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_10_gram280_run0 : Option (Grid 11) := box17503_10_gram280_run0Rows.map Grid.ofRows
private theorem box17503_10_gram280_run0_eq : (box17503_10_gram272_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_10_gram280_run0 := by decide +kernel

private theorem box17503_10_gram280_run : box17503_10_gram272_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_10_gram280_run0 :=
  box17503_10_gram280_run0_eq

private def box17503_10_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram280_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram280_left : Option (Grid 11) := box17503_10_gram280_leftRows.map Grid.ofRows
private theorem box17503_10_gram280_left_eq : splitChild? row17503Orientation.signs box17503_10_gram280_run0 0 0 1 8 (126034387028458) false = box17503_10_gram280_left := by decide +kernel

private def box17503_10_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram280_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram280_right : Option (Grid 11) := box17503_10_gram280_rightRows.map Grid.ofRows
private theorem box17503_10_gram280_right_eq : splitChild? row17503Orientation.signs box17503_10_gram280_run0 0 0 1 8 (126034387028458) true = box17503_10_gram280_right := by decide +kernel

private def box17503_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram280_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_10_gram281_run0 : Option (Grid 11) := box17503_10_gram281_run0Rows.map Grid.ofRows
private theorem box17503_10_gram281_run0_eq : (box17503_10_gram280_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_10_gram281_run0 := by decide +kernel

private theorem box17503_10_gram281_run : box17503_10_gram280_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_10_gram281_run0 :=
  box17503_10_gram281_run0_eq

def box17503_10_gram281 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_10_gram281_checked : box17503_10_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram280_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram281_run (by decide +kernel)

private def box17503_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram280_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a25151a870a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram282_run0 : Option (Grid 11) := box17503_10_gram282_run0Rows.map Grid.ofRows
private theorem box17503_10_gram282_run0_eq : (box17503_10_gram280_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a25151a870a887a3518384a1a381a0818031)) = box17503_10_gram282_run0 := by decide +kernel

private def box17503_10_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram282_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a251))).map Grid.toRows)
private def box17503_10_gram282_run8 : Option (Grid 11) := box17503_10_gram282_run8Rows.map Grid.ofRows
private theorem box17503_10_gram282_run8_eq : (box17503_10_gram282_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a251)) = box17503_10_gram282_run8 := by decide +kernel

private def box17503_10_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram282_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0))).map Grid.toRows)
private def box17503_10_gram282_run16 : Option (Grid 11) := box17503_10_gram282_run16Rows.map Grid.ofRows
private theorem box17503_10_gram282_run16_eq : (box17503_10_gram282_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a0)) = box17503_10_gram282_run16 := by decide +kernel

private def box17503_10_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram282_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_10_gram282_run24 : Option (Grid 11) := box17503_10_gram282_run24Rows.map Grid.ofRows
private theorem box17503_10_gram282_run24_eq : (box17503_10_gram282_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_10_gram282_run24 := by decide +kernel

private theorem box17503_10_gram282_run : box17503_10_gram280_right.bind (run row17503Orientation.signs 29 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a25151a870a887a3518384a1a381a0818031) = box17503_10_gram282_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a25151a870a887a3518384a1a381a0818031 box17503_10_gram282_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a251 box17503_10_gram282_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28572859184a97475a174a19781748184a082a0 box17503_10_gram282_run16_eq (box17503_10_gram282_run24_eq)))

def box17503_10_gram282 : Tree 11 := .close 29 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a087a285718387a182a14081a25151a870a887a3518384a1a381a0818031
private theorem box17503_10_gram282_checked : box17503_10_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram280_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram282_run (by decide +kernel)

def box17503_10_gram280 : Tree 11 := .split 2 0x53a8a381 1 8 (126034387028458) box17503_10_gram281 box17503_10_gram282
private theorem box17503_10_gram280_checked : box17503_10_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram272_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram280_run box17503_10_gram280_left_eq box17503_10_gram280_right_eq box17503_10_gram281_checked box17503_10_gram282_checked

def box17503_10_gram272 : Tree 11 := .split 3 0xa041408184a1 8 10 (-123794306852361) box17503_10_gram273 box17503_10_gram280
private theorem box17503_10_gram272_checked : box17503_10_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram271_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram272_run box17503_10_gram272_left_eq box17503_10_gram272_right_eq box17503_10_gram273_checked box17503_10_gram280_checked

private def box17503_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram271_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_10_gram283_run0 : Option (Grid 11) := box17503_10_gram283_run0Rows.map Grid.ofRows
private theorem box17503_10_gram283_run0_eq : (box17503_10_gram271_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram283_run0 := by decide +kernel

private theorem box17503_10_gram283_run : box17503_10_gram271_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram283_run0 :=
  box17503_10_gram283_run0_eq

private def box17503_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram283_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram283_left : Option (Grid 11) := box17503_10_gram283_leftRows.map Grid.ofRows
private theorem box17503_10_gram283_left_eq : splitChild? row17503Orientation.signs box17503_10_gram283_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram283_left := by decide +kernel

private def box17503_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram283_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram283_right : Option (Grid 11) := box17503_10_gram283_rightRows.map Grid.ofRows
private theorem box17503_10_gram283_right_eq : splitChild? row17503Orientation.signs box17503_10_gram283_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram283_right := by decide +kernel

private def box17503_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram283_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_10_gram284_run0 : Option (Grid 11) := box17503_10_gram284_run0Rows.map Grid.ofRows
private theorem box17503_10_gram284_run0_eq : (box17503_10_gram283_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_10_gram284_run0 := by decide +kernel

private theorem box17503_10_gram284_run : box17503_10_gram283_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_10_gram284_run0 :=
  box17503_10_gram284_run0_eq

private def box17503_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram284_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram284_left : Option (Grid 11) := box17503_10_gram284_leftRows.map Grid.ofRows
private theorem box17503_10_gram284_left_eq : splitChild? row17503Orientation.signs box17503_10_gram284_run0 0 0 1 8 (126034387028458) false = box17503_10_gram284_left := by decide +kernel

private def box17503_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram284_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram284_right : Option (Grid 11) := box17503_10_gram284_rightRows.map Grid.ofRows
private theorem box17503_10_gram284_right_eq : splitChild? row17503Orientation.signs box17503_10_gram284_run0 0 0 1 8 (126034387028458) true = box17503_10_gram284_right := by decide +kernel

private def box17503_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram284_left.bind (run row17503Orientation.signs 7 0x5183a081a04175a8408187318031))).map Grid.toRows)
private def box17503_10_gram285_run0 : Option (Grid 11) := box17503_10_gram285_run0Rows.map Grid.ofRows
private theorem box17503_10_gram285_run0_eq : (box17503_10_gram284_left.bind (run row17503Orientation.signs 7 0x5183a081a04175a8408187318031)) = box17503_10_gram285_run0 := by decide +kernel

private theorem box17503_10_gram285_run : box17503_10_gram284_left.bind (run row17503Orientation.signs 7 0x5183a081a04175a8408187318031) = box17503_10_gram285_run0 :=
  box17503_10_gram285_run0_eq

private def box17503_10_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram285_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram285_left : Option (Grid 11) := box17503_10_gram285_leftRows.map Grid.ofRows
private theorem box17503_10_gram285_left_eq : splitChild? row17503Orientation.signs box17503_10_gram285_run0 0 0 1 10 (86218335450390) false = box17503_10_gram285_left := by decide +kernel

private def box17503_10_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram285_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram285_right : Option (Grid 11) := box17503_10_gram285_rightRows.map Grid.ofRows
private theorem box17503_10_gram285_right_eq : splitChild? row17503Orientation.signs box17503_10_gram285_run0 0 0 1 10 (86218335450390) true = box17503_10_gram285_right := by decide +kernel

private def box17503_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram285_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a25190418731703184a051a85187a0877183708387a184a1))).map Grid.toRows)
private def box17503_10_gram286_run0 : Option (Grid 11) := box17503_10_gram286_run0Rows.map Grid.ofRows
private theorem box17503_10_gram286_run0_eq : (box17503_10_gram285_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a25190418731703184a051a85187a0877183708387a184a1)) = box17503_10_gram286_run0 := by decide +kernel

private def box17503_10_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram286_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a251904187317031))).map Grid.toRows)
private def box17503_10_gram286_run8 : Option (Grid 11) := box17503_10_gram286_run8Rows.map Grid.ofRows
private theorem box17503_10_gram286_run8_eq : (box17503_10_gram286_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a251904187317031)) = box17503_10_gram286_run8 := by decide +kernel

private def box17503_10_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram286_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087))).map Grid.toRows)
private def box17503_10_gram286_run16 : Option (Grid 11) := box17503_10_gram286_run16Rows.map Grid.ofRows
private theorem box17503_10_gram286_run16_eq : (box17503_10_gram286_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087)) = box17503_10_gram286_run16 := by decide +kernel

private def box17503_10_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram286_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_10_gram286_run24 : Option (Grid 11) := box17503_10_gram286_run24Rows.map Grid.ofRows
private theorem box17503_10_gram286_run24_eq : (box17503_10_gram286_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_10_gram286_run24 := by decide +kernel

private theorem box17503_10_gram286_run : box17503_10_gram285_left.bind (run row17503Orientation.signs 29 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a25190418731703184a051a85187a0877183708387a184a1) = box17503_10_gram286_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a25190418731703184a051a85187a0877183708387a184a1 box17503_10_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a251904187317031 box17503_10_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a2857285918475a1978184a082a0a9805187a087 box17503_10_gram286_run16_eq (box17503_10_gram286_run24_eq)))

def box17503_10_gram286 : Tree 11 := .close 29 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a285918475a182a1a25190418731703184a051a85187a0877183708387a184a1
private theorem box17503_10_gram286_checked : box17503_10_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram286_run (by decide +kernel)

private def box17503_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram285_right.bind (run row17503Orientation.signs 8 0x5187718387a187a384a1a381a081a37151a0))).map Grid.toRows)
private def box17503_10_gram287_run0 : Option (Grid 11) := box17503_10_gram287_run0Rows.map Grid.ofRows
private theorem box17503_10_gram287_run0_eq : (box17503_10_gram285_right.bind (run row17503Orientation.signs 8 0x5187718387a187a384a1a381a081a37151a0)) = box17503_10_gram287_run0 := by decide +kernel

private def box17503_10_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram287_run0.bind (run row17503Orientation.signs 1 0x5187))).map Grid.toRows)
private def box17503_10_gram287_run8 : Option (Grid 11) := box17503_10_gram287_run8Rows.map Grid.ofRows
private theorem box17503_10_gram287_run8_eq : (box17503_10_gram287_run0.bind (run row17503Orientation.signs 1 0x5187)) = box17503_10_gram287_run8 := by decide +kernel

private theorem box17503_10_gram287_run : box17503_10_gram285_right.bind (run row17503Orientation.signs 9 0x5187718387a187a384a1a381a081a37151a0) = box17503_10_gram287_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x5187718387a187a384a1a381a081a37151a0 box17503_10_gram287_run0_eq (box17503_10_gram287_run8_eq)

private def box17503_10_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram287_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram287_left : Option (Grid 11) := box17503_10_gram287_leftRows.map Grid.ofRows
private theorem box17503_10_gram287_left_eq : splitChild? row17503Orientation.signs box17503_10_gram287_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram287_left := by decide +kernel

private def box17503_10_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram287_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram287_right : Option (Grid 11) := box17503_10_gram287_rightRows.map Grid.ofRows
private theorem box17503_10_gram287_right_eq : splitChild? row17503Orientation.signs box17503_10_gram287_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram287_right := by decide +kernel

private def box17503_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram287_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a980918475a1a25184a051a882a5a081))).map Grid.toRows)
private def box17503_10_gram288_run0 : Option (Grid 11) := box17503_10_gram288_run0Rows.map Grid.ofRows
private theorem box17503_10_gram288_run0_eq : (box17503_10_gram287_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a980918475a1a25184a051a882a5a081)) = box17503_10_gram288_run0 := by decide +kernel

private def box17503_10_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram288_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0))).map Grid.toRows)
private def box17503_10_gram288_run8 : Option (Grid 11) := box17503_10_gram288_run8Rows.map Grid.ofRows
private theorem box17503_10_gram288_run8_eq : (box17503_10_gram288_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0)) = box17503_10_gram288_run8 := by decide +kernel

private theorem box17503_10_gram288_run : box17503_10_gram287_left.bind (run row17503Orientation.signs 16 0x312021a932a8927672a5a285978182a0a980918475a1a25184a051a882a5a081) = box17503_10_gram288_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312021a932a8927672a5a285978182a0a980918475a1a25184a051a882a5a081 box17503_10_gram288_run0_eq (box17503_10_gram288_run8_eq)

def box17503_10_gram288 : Tree 11 := .close 16 0x312021a932a8927672a5a285978182a0a980918475a1a25184a051a882a5a081
private theorem box17503_10_gram288_checked : box17503_10_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram287_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram288_run (by decide +kernel)

private def box17503_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram287_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1408184a0))).map Grid.toRows)
private def box17503_10_gram289_run0 : Option (Grid 11) := box17503_10_gram289_run0Rows.map Grid.ofRows
private theorem box17503_10_gram289_run0_eq : (box17503_10_gram287_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1408184a0)) = box17503_10_gram289_run0 := by decide +kernel

private def box17503_10_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram289_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a0))).map Grid.toRows)
private def box17503_10_gram289_run8 : Option (Grid 11) := box17503_10_gram289_run8Rows.map Grid.ofRows
private theorem box17503_10_gram289_run8_eq : (box17503_10_gram289_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a0)) = box17503_10_gram289_run8 := by decide +kernel

private def box17503_10_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram289_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_10_gram289_run16 : Option (Grid 11) := box17503_10_gram289_run16Rows.map Grid.ofRows
private theorem box17503_10_gram289_run16_eq : (box17503_10_gram289_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_10_gram289_run16 := by decide +kernel

private theorem box17503_10_gram289_run : box17503_10_gram287_right.bind (run row17503Orientation.signs 22 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1408184a0) = box17503_10_gram289_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1408184a0 box17503_10_gram289_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a99276a285918482a1a9819781a251725184a0 box17503_10_gram289_run8_eq (box17503_10_gram289_run16_eq))

def box17503_10_gram289 : Tree 11 := .close 22 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1408184a0
private theorem box17503_10_gram289_checked : box17503_10_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram287_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram289_run (by decide +kernel)

def box17503_10_gram287 : Tree 11 := .split 9 0x5187718387a187a384a1a381a081a37151a0 8 10 (-136319630653018) box17503_10_gram288 box17503_10_gram289
private theorem box17503_10_gram287_checked : box17503_10_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram285_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram287_run box17503_10_gram287_left_eq box17503_10_gram287_right_eq box17503_10_gram288_checked box17503_10_gram289_checked

def box17503_10_gram285 : Tree 11 := .split 7 0x5183a081a04175a8408187318031 1 10 (86218335450390) box17503_10_gram286 box17503_10_gram287
private theorem box17503_10_gram285_checked : box17503_10_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram284_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram285_run box17503_10_gram285_left_eq box17503_10_gram285_right_eq box17503_10_gram286_checked box17503_10_gram287_checked

private def box17503_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram284_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_10_gram290_run0 : Option (Grid 11) := box17503_10_gram290_run0Rows.map Grid.ofRows
private theorem box17503_10_gram290_run0_eq : (box17503_10_gram284_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_10_gram290_run0 := by decide +kernel

private theorem box17503_10_gram290_run : box17503_10_gram284_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_10_gram290_run0 :=
  box17503_10_gram290_run0_eq

private def box17503_10_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram290_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram290_left : Option (Grid 11) := box17503_10_gram290_leftRows.map Grid.ofRows
private theorem box17503_10_gram290_left_eq : splitChild? row17503Orientation.signs box17503_10_gram290_run0 0 0 1 10 (86218335450390) false = box17503_10_gram290_left := by decide +kernel

private def box17503_10_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram290_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram290_right : Option (Grid 11) := box17503_10_gram290_rightRows.map Grid.ofRows
private theorem box17503_10_gram290_right_eq : splitChild? row17503Orientation.signs box17503_10_gram290_run0 0 0 1 10 (86218335450390) true = box17503_10_gram290_right := by decide +kernel

private def box17503_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram290_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram291_run0 : Option (Grid 11) := box17503_10_gram291_run0Rows.map Grid.ofRows
private theorem box17503_10_gram291_run0_eq : (box17503_10_gram290_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram291_run0 := by decide +kernel

private theorem box17503_10_gram291_run : box17503_10_gram290_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram291_run0 :=
  box17503_10_gram291_run0_eq

private def box17503_10_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram291_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram291_left : Option (Grid 11) := box17503_10_gram291_leftRows.map Grid.ofRows
private theorem box17503_10_gram291_left_eq : splitChild? row17503Orientation.signs box17503_10_gram291_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram291_left := by decide +kernel

private def box17503_10_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram291_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram291_right : Option (Grid 11) := box17503_10_gram291_rightRows.map Grid.ofRows
private theorem box17503_10_gram291_right_eq : splitChild? row17503Orientation.signs box17503_10_gram291_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram291_right := by decide +kernel

private def box17503_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram291_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a89041512050a882a584a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram292_run0 : Option (Grid 11) := box17503_10_gram292_run0Rows.map Grid.ofRows
private theorem box17503_10_gram292_run0_eq : (box17503_10_gram291_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a89041512050a882a584a140a1a381a081)) = box17503_10_gram292_run0 := by decide +kernel

private def box17503_10_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram292_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a8))).map Grid.toRows)
private def box17503_10_gram292_run8 : Option (Grid 11) := box17503_10_gram292_run8Rows.map Grid.ofRows
private theorem box17503_10_gram292_run8_eq : (box17503_10_gram292_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a8)) = box17503_10_gram292_run8 := by decide +kernel

private def box17503_10_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram292_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a0))).map Grid.toRows)
private def box17503_10_gram292_run16 : Option (Grid 11) := box17503_10_gram292_run16Rows.map Grid.ofRows
private theorem box17503_10_gram292_run16_eq : (box17503_10_gram292_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a0)) = box17503_10_gram292_run16 := by decide +kernel

private def box17503_10_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram292_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a980))).map Grid.toRows)
private def box17503_10_gram292_run24 : Option (Grid 11) := box17503_10_gram292_run24Rows.map Grid.ofRows
private theorem box17503_10_gram292_run24_eq : (box17503_10_gram292_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a980)) = box17503_10_gram292_run24 := by decide +kernel

private def box17503_10_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram292_run24.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a28492))).map Grid.toRows)
private def box17503_10_gram292_run32 : Option (Grid 11) := box17503_10_gram292_run32Rows.map Grid.ofRows
private theorem box17503_10_gram292_run32_eq : (box17503_10_gram292_run24.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a28492)) = box17503_10_gram292_run32 := by decide +kernel

private theorem box17503_10_gram292_run : box17503_10_gram291_left.bind (run row17503Orientation.signs 40 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a89041512050a882a584a140a1a381a081) = box17503_10_gram292_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a89041512050a882a584a140a1a381a081 box17503_10_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a8 box17503_10_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a0 box17503_10_gram292_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a980 box17503_10_gram292_run24_eq (box17503_10_gram292_run32_eq))))

def box17503_10_gram292 : Tree 11 := .close 40 0x219821a772969276a285819491a284929762a94292a182a172a142a121a0a98042989276a28591a2a08272a182a042a02180213032a8a28582a0a251a98051a89041512050a882a584a140a1a381a081
private theorem box17503_10_gram292_checked : box17503_10_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram291_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram292_run (by decide +kernel)

private def box17503_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram291_right.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184518387a153a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram293_run0 : Option (Grid 11) := box17503_10_gram293_run0Rows.map Grid.ofRows
private theorem box17503_10_gram293_run0_eq : (box17503_10_gram291_right.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184518387a153a887a384a140a1a381a081)) = box17503_10_gram293_run0 := by decide +kernel

private def box17503_10_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram293_run0.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184))).map Grid.toRows)
private def box17503_10_gram293_run8 : Option (Grid 11) := box17503_10_gram293_run8Rows.map Grid.ofRows
private theorem box17503_10_gram293_run8_eq : (box17503_10_gram293_run0.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184)) = box17503_10_gram293_run8 := by decide +kernel

private def box17503_10_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram293_run8.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384))).map Grid.toRows)
private def box17503_10_gram293_run16 : Option (Grid 11) := box17503_10_gram293_run16Rows.map Grid.ofRows
private theorem box17503_10_gram293_run16_eq : (box17503_10_gram293_run8.bind (run row17503Orientation.signs 8 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384)) = box17503_10_gram293_run16 := by decide +kernel

private def box17503_10_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram293_run16.bind (run row17503Orientation.signs 7 0x9142913242a12130321021a932a8))).map Grid.toRows)
private def box17503_10_gram293_run24 : Option (Grid 11) := box17503_10_gram293_run24Rows.map Grid.ofRows
private theorem box17503_10_gram293_run24_eq : (box17503_10_gram293_run16.bind (run row17503Orientation.signs 7 0x9142913242a12130321021a932a8)) = box17503_10_gram293_run24 := by decide +kernel

private theorem box17503_10_gram293_run : box17503_10_gram291_right.bind (run row17503Orientation.signs 31 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184518387a153a887a384a140a1a381a081) = box17503_10_gram293_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184518387a153a887a384a140a1a381a081 box17503_10_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184 box17503_10_gram293_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384 box17503_10_gram293_run16_eq (box17503_10_gram293_run24_eq)))

def box17503_10_gram293 : Tree 11 := .close 31 0x9142913242a12130321021a932a842989276a285728582a042a0a9809384904375a197814381a251904151a89184518387a153a887a384a140a1a381a081
private theorem box17503_10_gram293_checked : box17503_10_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram291_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram293_run (by decide +kernel)

def box17503_10_gram291 : Tree 11 := .split 1 0xa041 8 10 (-136319630653018) box17503_10_gram292 box17503_10_gram293
private theorem box17503_10_gram291_checked : box17503_10_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram290_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram291_run box17503_10_gram291_left_eq box17503_10_gram291_right_eq box17503_10_gram292_checked box17503_10_gram293_checked

private def box17503_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram290_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram294_run0 : Option (Grid 11) := box17503_10_gram294_run0Rows.map Grid.ofRows
private theorem box17503_10_gram294_run0_eq : (box17503_10_gram290_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram294_run0 := by decide +kernel

private theorem box17503_10_gram294_run : box17503_10_gram290_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram294_run0 :=
  box17503_10_gram294_run0_eq

private def box17503_10_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram294_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram294_left : Option (Grid 11) := box17503_10_gram294_leftRows.map Grid.ofRows
private theorem box17503_10_gram294_left_eq : splitChild? row17503Orientation.signs box17503_10_gram294_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram294_left := by decide +kernel

private def box17503_10_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram294_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram294_right : Option (Grid 11) := box17503_10_gram294_rightRows.map Grid.ofRows
private theorem box17503_10_gram294_right_eq : splitChild? row17503Orientation.signs box17503_10_gram294_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram294_right := by decide +kernel

private def box17503_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram294_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_10_gram295_run0 : Option (Grid 11) := box17503_10_gram295_run0Rows.map Grid.ofRows
private theorem box17503_10_gram295_run0_eq : (box17503_10_gram294_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_10_gram295_run0 := by decide +kernel

private theorem box17503_10_gram295_run : box17503_10_gram294_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_10_gram295_run0 :=
  box17503_10_gram295_run0_eq

private def box17503_10_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram295_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram295_left : Option (Grid 11) := box17503_10_gram295_leftRows.map Grid.ofRows
private theorem box17503_10_gram295_left_eq : splitChild? row17503Orientation.signs box17503_10_gram295_run0 0 0 1 8 (138186364133098) false = box17503_10_gram295_left := by decide +kernel

private def box17503_10_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram295_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram295_right : Option (Grid 11) := box17503_10_gram295_rightRows.map Grid.ofRows
private theorem box17503_10_gram295_right_eq : splitChild? row17503Orientation.signs box17503_10_gram295_run0 0 0 1 8 (138186364133098) true = box17503_10_gram295_right := by decide +kernel

private def box17503_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram295_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a02180215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_10_gram296_run0 : Option (Grid 11) := box17503_10_gram296_run0Rows.map Grid.ofRows
private theorem box17503_10_gram296_run0_eq : (box17503_10_gram295_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a02180215051a850a89184518384a1a0818031)) = box17503_10_gram296_run0 := by decide +kernel

private def box17503_10_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram296_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a02180))).map Grid.toRows)
private def box17503_10_gram296_run8 : Option (Grid 11) := box17503_10_gram296_run8Rows.map Grid.ofRows
private theorem box17503_10_gram296_run8_eq : (box17503_10_gram296_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a981a25182a02180)) = box17503_10_gram296_run8 := by decide +kernel

private def box17503_10_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram296_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram296_run16 : Option (Grid 11) := box17503_10_gram296_run16Rows.map Grid.ofRows
private theorem box17503_10_gram296_run16_eq : (box17503_10_gram296_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram296_run16 := by decide +kernel

private theorem box17503_10_gram296_run : box17503_10_gram295_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a981a25182a02180215051a850a89184518384a1a0818031) = box17503_10_gram296_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a981a25182a02180215051a850a89184518384a1a0818031 box17503_10_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a981a25182a02180 box17503_10_gram296_run8_eq (box17503_10_gram296_run16_eq))

def box17503_10_gram296 : Tree 11 := .close 17 0x21a77296a28597a192a1a981a25182a02180215051a850a89184518384a1a0818031
private theorem box17503_10_gram296_checked : box17503_10_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram295_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram296_run (by decide +kernel)

private def box17503_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram295_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a94182a09184908384a140a19381a0818031))).map Grid.toRows)
private def box17503_10_gram297_run0 : Option (Grid 11) := box17503_10_gram297_run0Rows.map Grid.ofRows
private theorem box17503_10_gram297_run0_eq : (box17503_10_gram295_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a94182a09184908384a140a19381a0818031)) = box17503_10_gram297_run0 := by decide +kernel

private def box17503_10_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram297_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a941))).map Grid.toRows)
private def box17503_10_gram297_run8 : Option (Grid 11) := box17503_10_gram297_run8Rows.map Grid.ofRows
private theorem box17503_10_gram297_run8_eq : (box17503_10_gram297_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a941)) = box17503_10_gram297_run8 := by decide +kernel

private def box17503_10_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram297_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_10_gram297_run16 : Option (Grid 11) := box17503_10_gram297_run16Rows.map Grid.ofRows
private theorem box17503_10_gram297_run16_eq : (box17503_10_gram297_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_10_gram297_run16 := by decide +kernel

private theorem box17503_10_gram297_run : box17503_10_gram295_right.bind (run row17503Orientation.signs 20 0x21a77296a28597a192a182a021a0a980a285908490a1a94182a09184908384a140a19381a0818031) = box17503_10_gram297_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a182a021a0a980a285908490a1a94182a09184908384a140a19381a0818031 box17503_10_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a182a021a0a980a285908490a1a941 box17503_10_gram297_run8_eq (box17503_10_gram297_run16_eq))

def box17503_10_gram297 : Tree 11 := .close 20 0x21a77296a28597a192a182a021a0a980a285908490a1a94182a09184908384a140a19381a0818031
private theorem box17503_10_gram297_checked : box17503_10_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram295_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram297_run (by decide +kernel)

def box17503_10_gram295 : Tree 11 := .split 3 0x53a882a5a285 1 8 (138186364133098) box17503_10_gram296 box17503_10_gram297
private theorem box17503_10_gram295_checked : box17503_10_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram294_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram295_run box17503_10_gram295_left_eq box17503_10_gram295_right_eq box17503_10_gram296_checked box17503_10_gram297_checked

private def box17503_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram294_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a98051a89041512050a8918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram298_run0 : Option (Grid 11) := box17503_10_gram298_run0Rows.map Grid.ofRows
private theorem box17503_10_gram298_run0_eq : (box17503_10_gram294_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a98051a89041512050a8918484a140a1a081)) = box17503_10_gram298_run0 := by decide +kernel

private def box17503_10_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram298_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a980))).map Grid.toRows)
private def box17503_10_gram298_run8 : Option (Grid 11) := box17503_10_gram298_run8Rows.map Grid.ofRows
private theorem box17503_10_gram298_run8_eq : (box17503_10_gram298_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a980)) = box17503_10_gram298_run8 := by decide +kernel

private def box17503_10_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram298_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0))).map Grid.toRows)
private def box17503_10_gram298_run16 : Option (Grid 11) := box17503_10_gram298_run16Rows.map Grid.ofRows
private theorem box17503_10_gram298_run16_eq : (box17503_10_gram298_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285976292a172a182a021a0)) = box17503_10_gram298_run16 := by decide +kernel

private def box17503_10_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram298_run16.bind (run row17503Orientation.signs 2 0xa24121a0))).map Grid.toRows)
private def box17503_10_gram298_run24 : Option (Grid 11) := box17503_10_gram298_run24Rows.map Grid.ofRows
private theorem box17503_10_gram298_run24_eq : (box17503_10_gram298_run16.bind (run row17503Orientation.signs 2 0xa24121a0)) = box17503_10_gram298_run24 := by decide +kernel

private theorem box17503_10_gram298_run : box17503_10_gram294_right.bind (run row17503Orientation.signs 26 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a98051a89041512050a8918484a140a1a081) = box17503_10_gram298_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a98051a89041512050a8918484a140a1a081 box17503_10_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a980 box17503_10_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa24121a042989276a285976292a172a182a021a0 box17503_10_gram298_run16_eq (box17503_10_gram298_run24_eq)))

def box17503_10_gram298 : Tree 11 := .close 26 0xa24121a042989276a285976292a172a182a021a0a285a08282a042a0a28582a0a251a98051a89041512050a8918484a140a1a081
private theorem box17503_10_gram298_checked : box17503_10_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram294_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram298_run (by decide +kernel)

def box17503_10_gram294 : Tree 11 := .split 1 0xa041 8 10 (-136319630653018) box17503_10_gram295 box17503_10_gram298
private theorem box17503_10_gram294_checked : box17503_10_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram290_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram294_run box17503_10_gram294_left_eq box17503_10_gram294_right_eq box17503_10_gram295_checked box17503_10_gram298_checked

def box17503_10_gram290 : Tree 11 := .split 3 0x408184a18031 1 10 (86218335450390) box17503_10_gram291 box17503_10_gram294
private theorem box17503_10_gram290_checked : box17503_10_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram284_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram290_run box17503_10_gram290_left_eq box17503_10_gram290_right_eq box17503_10_gram291_checked box17503_10_gram294_checked

def box17503_10_gram284 : Tree 11 := .split 1 0x82a5 1 8 (126034387028458) box17503_10_gram285 box17503_10_gram290
private theorem box17503_10_gram284_checked : box17503_10_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram283_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram284_run box17503_10_gram284_left_eq box17503_10_gram284_right_eq box17503_10_gram285_checked box17503_10_gram290_checked

private def box17503_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram283_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram299_run0 : Option (Grid 11) := box17503_10_gram299_run0Rows.map Grid.ofRows
private theorem box17503_10_gram299_run0_eq : (box17503_10_gram283_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram299_run0 := by decide +kernel

private theorem box17503_10_gram299_run : box17503_10_gram283_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram299_run0 :=
  box17503_10_gram299_run0_eq

private def box17503_10_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram299_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram299_left : Option (Grid 11) := box17503_10_gram299_leftRows.map Grid.ofRows
private theorem box17503_10_gram299_left_eq : splitChild? row17503Orientation.signs box17503_10_gram299_run0 0 0 1 8 (126034387028458) false = box17503_10_gram299_left := by decide +kernel

private def box17503_10_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram299_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram299_right : Option (Grid 11) := box17503_10_gram299_rightRows.map Grid.ofRows
private theorem box17503_10_gram299_right_eq : splitChild? row17503Orientation.signs box17503_10_gram299_run0 0 0 1 8 (126034387028458) true = box17503_10_gram299_right := by decide +kernel

private def box17503_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram299_left.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183a07353a870a884a1a381a08187318031))).map Grid.toRows)
private def box17503_10_gram300_run0 : Option (Grid 11) := box17503_10_gram300_run0Rows.map Grid.ofRows
private theorem box17503_10_gram300_run0_eq : (box17503_10_gram299_left.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183a07353a870a884a1a381a08187318031)) = box17503_10_gram300_run0 := by decide +kernel

private def box17503_10_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183))).map Grid.toRows)
private def box17503_10_gram300_run8 : Option (Grid 11) := box17503_10_gram300_run8Rows.map Grid.ofRows
private theorem box17503_10_gram300_run8_eq : (box17503_10_gram300_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183)) = box17503_10_gram300_run8 := by decide +kernel

private def box17503_10_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run8.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a285))).map Grid.toRows)
private def box17503_10_gram300_run16 : Option (Grid 11) := box17503_10_gram300_run16Rows.map Grid.ofRows
private theorem box17503_10_gram300_run16_eq : (box17503_10_gram300_run8.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a285)) = box17503_10_gram300_run16 := by decide +kernel

private def box17503_10_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run16.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a285))).map Grid.toRows)
private def box17503_10_gram300_run24 : Option (Grid 11) := box17503_10_gram300_run24Rows.map Grid.ofRows
private theorem box17503_10_gram300_run24_eq : (box17503_10_gram300_run16.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a285)) = box17503_10_gram300_run24 := by decide +kernel

private def box17503_10_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run24.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1))).map Grid.toRows)
private def box17503_10_gram300_run32 : Option (Grid 11) := box17503_10_gram300_run32Rows.map Grid.ofRows
private theorem box17503_10_gram300_run32_eq : (box17503_10_gram300_run24.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1)) = box17503_10_gram300_run32 := by decide +kernel

private def box17503_10_gram300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run32.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1))).map Grid.toRows)
private def box17503_10_gram300_run40 : Option (Grid 11) := box17503_10_gram300_run40Rows.map Grid.ofRows
private theorem box17503_10_gram300_run40_eq : (box17503_10_gram300_run32.bind (run row17503Orientation.signs 8 0xa14221a04298a08792767083924387a172a1)) = box17503_10_gram300_run40 := by decide +kernel

private def box17503_10_gram300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram300_run40.bind (run row17503Orientation.signs 1 0xa142))).map Grid.toRows)
private def box17503_10_gram300_run48 : Option (Grid 11) := box17503_10_gram300_run48Rows.map Grid.ofRows
private theorem box17503_10_gram300_run48_eq : (box17503_10_gram300_run40.bind (run row17503Orientation.signs 1 0xa142)) = box17503_10_gram300_run48 := by decide +kernel

private theorem box17503_10_gram300_run : box17503_10_gram299_left.bind (run row17503Orientation.signs 49 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183a07353a870a884a1a381a08187318031) = box17503_10_gram300_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183a07353a870a884a1a381a08187318031 box17503_10_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183 box17503_10_gram300_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a285 box17503_10_gram300_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a285 box17503_10_gram300_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1 box17503_10_gram300_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa14221a04298a08792767083924387a172a1 box17503_10_gram300_run40_eq (box17503_10_gram300_run48_eq))))))

def box17503_10_gram300 : Tree 11 := .close 49 0xa14221a04298a08792767083924387a172a1324042989276a28587a292a172a142a1a981938182a021a0a285438182a0a28582a042a0a2859184408184a082a0a28582a1a28582a14081a25184a051a85183a07353a870a884a1a381a08187318031
private theorem box17503_10_gram300_checked : box17503_10_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram299_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram300_run (by decide +kernel)

private def box17503_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram299_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram301_run0 : Option (Grid 11) := box17503_10_gram301_run0Rows.map Grid.ofRows
private theorem box17503_10_gram301_run0_eq : (box17503_10_gram299_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram301_run0 := by decide +kernel

private theorem box17503_10_gram301_run : box17503_10_gram299_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram301_run0 :=
  box17503_10_gram301_run0_eq

private def box17503_10_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram301_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram301_left : Option (Grid 11) := box17503_10_gram301_leftRows.map Grid.ofRows
private theorem box17503_10_gram301_left_eq : splitChild? row17503Orientation.signs box17503_10_gram301_run0 0 0 1 10 (86218335450390) false = box17503_10_gram301_left := by decide +kernel

private def box17503_10_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram301_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram301_right : Option (Grid 11) := box17503_10_gram301_rightRows.map Grid.ofRows
private theorem box17503_10_gram301_right_eq : splitChild? row17503Orientation.signs box17503_10_gram301_run0 0 0 1 10 (86218335450390) true = box17503_10_gram301_right := by decide +kernel

private def box17503_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram301_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1748175a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_10_gram302_run0 : Option (Grid 11) := box17503_10_gram302_run0Rows.map Grid.ofRows
private theorem box17503_10_gram302_run0_eq : (box17503_10_gram301_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1748175a8918487a384a1a381a081a371)) = box17503_10_gram302_run0 := by decide +kernel

private def box17503_10_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram302_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1))).map Grid.toRows)
private def box17503_10_gram302_run8 : Option (Grid 11) := box17503_10_gram302_run8Rows.map Grid.ofRows
private theorem box17503_10_gram302_run8_eq : (box17503_10_gram302_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1)) = box17503_10_gram302_run8 := by decide +kernel

private def box17503_10_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram302_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a0))).map Grid.toRows)
private def box17503_10_gram302_run16 : Option (Grid 11) := box17503_10_gram302_run16Rows.map Grid.ofRows
private theorem box17503_10_gram302_run16_eq : (box17503_10_gram302_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a0)) = box17503_10_gram302_run16 := by decide +kernel

private def box17503_10_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram302_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a4))).map Grid.toRows)
private def box17503_10_gram302_run24 : Option (Grid 11) := box17503_10_gram302_run24Rows.map Grid.ofRows
private theorem box17503_10_gram302_run24_eq : (box17503_10_gram302_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a4)) = box17503_10_gram302_run24 := by decide +kernel

private def box17503_10_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram302_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a2857285))).map Grid.toRows)
private def box17503_10_gram302_run32 : Option (Grid 11) := box17503_10_gram302_run32Rows.map Grid.ofRows
private theorem box17503_10_gram302_run32_eq : (box17503_10_gram302_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a2857285)) = box17503_10_gram302_run32 := by decide +kernel

private theorem box17503_10_gram302_run : box17503_10_gram301_left.bind (run row17503Orientation.signs 40 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1748175a8918487a384a1a381a081a371) = box17503_10_gram302_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1748175a8918487a384a1a381a081a371 box17503_10_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1 box17503_10_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a0 box17503_10_gram302_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a4 box17503_10_gram302_run24_eq (box17503_10_gram302_run32_eq))))

def box17503_10_gram302 : Tree 11 := .close 40 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a0518791a49184a97475a174a197814081a25184a051a850a85187a08771835183708387a1748175a8918487a384a1a381a081a371
private theorem box17503_10_gram302_checked : box17503_10_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram302_run (by decide +kernel)

private def box17503_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram301_right.bind (run row17503Orientation.signs 6 0x51a487a384a1a381a081a371))).map Grid.toRows)
private def box17503_10_gram303_run0 : Option (Grid 11) := box17503_10_gram303_run0Rows.map Grid.ofRows
private theorem box17503_10_gram303_run0_eq : (box17503_10_gram301_right.bind (run row17503Orientation.signs 6 0x51a487a384a1a381a081a371)) = box17503_10_gram303_run0 := by decide +kernel

private theorem box17503_10_gram303_run : box17503_10_gram301_right.bind (run row17503Orientation.signs 6 0x51a487a384a1a381a081a371) = box17503_10_gram303_run0 :=
  box17503_10_gram303_run0_eq

private def box17503_10_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram303_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram303_left : Option (Grid 11) := box17503_10_gram303_leftRows.map Grid.ofRows
private theorem box17503_10_gram303_left_eq : splitChild? row17503Orientation.signs box17503_10_gram303_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram303_left := by decide +kernel

private def box17503_10_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram303_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram303_right : Option (Grid 11) := box17503_10_gram303_rightRows.map Grid.ofRows
private theorem box17503_10_gram303_right_eq : splitChild? row17503Orientation.signs box17503_10_gram303_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram303_right := by decide +kernel

private def box17503_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram303_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381a251904184a051a887a1a081408184a0))).map Grid.toRows)
private def box17503_10_gram304_run0 : Option (Grid 11) := box17503_10_gram304_run0Rows.map Grid.ofRows
private theorem box17503_10_gram304_run0_eq : (box17503_10_gram303_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381a251904184a051a887a1a081408184a0)) = box17503_10_gram304_run0 := by decide +kernel

private def box17503_10_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram304_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381))).map Grid.toRows)
private def box17503_10_gram304_run8 : Option (Grid 11) := box17503_10_gram304_run8Rows.map Grid.ofRows
private theorem box17503_10_gram304_run8_eq : (box17503_10_gram304_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381)) = box17503_10_gram304_run8 := by decide +kernel

private def box17503_10_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram304_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28572859781))).map Grid.toRows)
private def box17503_10_gram304_run16 : Option (Grid 11) := box17503_10_gram304_run16Rows.map Grid.ofRows
private theorem box17503_10_gram304_run16_eq : (box17503_10_gram304_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28572859781)) = box17503_10_gram304_run16 := by decide +kernel

private def box17503_10_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram304_run16.bind (run row17503Orientation.signs 3 0x9183934242a1))).map Grid.toRows)
private def box17503_10_gram304_run24 : Option (Grid 11) := box17503_10_gram304_run24Rows.map Grid.ofRows
private theorem box17503_10_gram304_run24_eq : (box17503_10_gram304_run16.bind (run row17503Orientation.signs 3 0x9183934242a1)) = box17503_10_gram304_run24 := by decide +kernel

private theorem box17503_10_gram304_run : box17503_10_gram303_left.bind (run row17503Orientation.signs 27 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381a251904184a051a887a1a081408184a0) = box17503_10_gram304_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381a251904184a051a887a1a081408184a0 box17503_10_gram304_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381 box17503_10_gram304_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9183934242a121a0321021a942989276a28572859781 box17503_10_gram304_run16_eq (box17503_10_gram304_run24_eq)))

def box17503_10_gram304 : Tree 11 := .close 27 0x9183934242a121a0321021a942989276a2857285978182a042a0a98082a59184904375a14381a251904184a051a887a1a081408184a0
private theorem box17503_10_gram304_checked : box17503_10_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram304_run (by decide +kernel)

private def box17503_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram303_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a981978184a082a0918475a14081a25184a051a8a087708387a184a1a081))).map Grid.toRows)
private def box17503_10_gram305_run0 : Option (Grid 11) := box17503_10_gram305_run0Rows.map Grid.ofRows
private theorem box17503_10_gram305_run0_eq : (box17503_10_gram303_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a981978184a082a0918475a14081a25184a051a8a087708387a184a1a081)) = box17503_10_gram305_run0 := by decide +kernel

private def box17503_10_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a981978184a082a0918475a14081))).map Grid.toRows)
private def box17503_10_gram305_run8 : Option (Grid 11) := box17503_10_gram305_run8Rows.map Grid.ofRows
private theorem box17503_10_gram305_run8_eq : (box17503_10_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a981978184a082a0918475a14081)) = box17503_10_gram305_run8 := by decide +kernel

private def box17503_10_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram305_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_10_gram305_run16 : Option (Grid 11) := box17503_10_gram305_run16Rows.map Grid.ofRows
private theorem box17503_10_gram305_run16_eq : (box17503_10_gram305_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_10_gram305_run16 := by decide +kernel

private theorem box17503_10_gram305_run : box17503_10_gram303_right.bind (run row17503Orientation.signs 21 0xa21021a99276a28572859184a981978184a082a0918475a14081a25184a051a8a087708387a184a1a081) = box17503_10_gram305_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28572859184a981978184a082a0918475a14081a25184a051a8a087708387a184a1a081 box17503_10_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28572859184a981978184a082a0918475a14081 box17503_10_gram305_run8_eq (box17503_10_gram305_run16_eq))

def box17503_10_gram305 : Tree 11 := .close 21 0xa21021a99276a28572859184a981978184a082a0918475a14081a25184a051a8a087708387a184a1a081
private theorem box17503_10_gram305_checked : box17503_10_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram305_run (by decide +kernel)

def box17503_10_gram303 : Tree 11 := .split 6 0x51a487a384a1a381a081a371 8 10 (-111268983051704) box17503_10_gram304 box17503_10_gram305
private theorem box17503_10_gram303_checked : box17503_10_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram301_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram303_run box17503_10_gram303_left_eq box17503_10_gram303_right_eq box17503_10_gram304_checked box17503_10_gram305_checked

def box17503_10_gram301 : Tree 11 := .split 1 0x8031 1 10 (86218335450390) box17503_10_gram302 box17503_10_gram303
private theorem box17503_10_gram301_checked : box17503_10_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram301_run box17503_10_gram301_left_eq box17503_10_gram301_right_eq box17503_10_gram302_checked box17503_10_gram303_checked

def box17503_10_gram299 : Tree 11 := .split 3 0xa041408184a1 1 8 (126034387028458) box17503_10_gram300 box17503_10_gram301
private theorem box17503_10_gram299_checked : box17503_10_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram299_run box17503_10_gram299_left_eq box17503_10_gram299_right_eq box17503_10_gram300_checked box17503_10_gram301_checked

def box17503_10_gram283 : Tree 11 := .split 1 0xa371 8 10 (-123794306852361) box17503_10_gram284 box17503_10_gram299
private theorem box17503_10_gram283_checked : box17503_10_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram283_run box17503_10_gram283_left_eq box17503_10_gram283_right_eq box17503_10_gram284_checked box17503_10_gram299_checked

def box17503_10_gram271 : Tree 11 := .split 0 0x0 1 10 (73693011649733) box17503_10_gram272 box17503_10_gram283
theorem box17503_10_gram271_checked : box17503_10_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram270_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram271_run box17503_10_gram271_left_eq box17503_10_gram271_right_eq box17503_10_gram272_checked box17503_10_gram283_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

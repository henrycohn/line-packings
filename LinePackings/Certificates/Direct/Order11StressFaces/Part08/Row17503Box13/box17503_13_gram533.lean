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
private theorem box17503_13_gram533_run : box17503_13_gram532_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram532_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram532_left

private def box17503_13_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram532_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram533_left : Option (Grid 11) := box17503_13_gram533_leftRows.map Grid.ofRows
private theorem box17503_13_gram533_left_eq : splitChild? row17503Orientation.signs box17503_13_gram532_left 0 0 8 10 (-76457783358415) false = box17503_13_gram533_left := by decide +kernel

private def box17503_13_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram532_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram533_right : Option (Grid 11) := box17503_13_gram533_rightRows.map Grid.ofRows
private theorem box17503_13_gram533_right_eq : splitChild? row17503Orientation.signs box17503_13_gram532_left 0 0 8 10 (-76457783358415) true = box17503_13_gram533_right := by decide +kernel

private theorem box17503_13_gram534_run : box17503_13_gram533_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram533_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram533_left

private def box17503_13_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram533_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram534_left : Option (Grid 11) := box17503_13_gram534_leftRows.map Grid.ofRows
private theorem box17503_13_gram534_left_eq : splitChild? row17503Orientation.signs box17503_13_gram533_left 0 0 1 8 (176191523173517) false = box17503_13_gram534_left := by decide +kernel

private def box17503_13_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram533_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram534_right : Option (Grid 11) := box17503_13_gram534_rightRows.map Grid.ofRows
private theorem box17503_13_gram534_right_eq : splitChild? row17503Orientation.signs box17503_13_gram533_left 0 0 1 8 (176191523173517) true = box17503_13_gram534_right := by decide +kernel

private def box17503_13_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram534_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a1938151a891835183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_13_gram535_run0 : Option (Grid 11) := box17503_13_gram535_run0Rows.map Grid.ofRows
private theorem box17503_13_gram535_run0_eq : (box17503_13_gram534_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a1938151a891835183a08153a8a083a3818031)) = box17503_13_gram535_run0 := by decide +kernel

private def box17503_13_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a19381))).map Grid.toRows)
private def box17503_13_gram535_run8 : Option (Grid 11) := box17503_13_gram535_run8Rows.map Grid.ofRows
private theorem box17503_13_gram535_run8_eq : (box17503_13_gram535_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a19381)) = box17503_13_gram535_run8 := by decide +kernel

private def box17503_13_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a251))).map Grid.toRows)
private def box17503_13_gram535_run16 : Option (Grid 11) := box17503_13_gram535_run16Rows.map Grid.ofRows
private theorem box17503_13_gram535_run16_eq : (box17503_13_gram535_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a251)) = box17503_13_gram535_run16 := by decide +kernel

private def box17503_13_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a285))).map Grid.toRows)
private def box17503_13_gram535_run24 : Option (Grid 11) := box17503_13_gram535_run24Rows.map Grid.ofRows
private theorem box17503_13_gram535_run24_eq : (box17503_13_gram535_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a285)) = box17503_13_gram535_run24 := by decide +kernel

private def box17503_13_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a98051875087))).map Grid.toRows)
private def box17503_13_gram535_run32 : Option (Grid 11) := box17503_13_gram535_run32Rows.map Grid.ofRows
private theorem box17503_13_gram535_run32_eq : (box17503_13_gram535_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a98051875087)) = box17503_13_gram535_run32 := by decide +kernel

private def box17503_13_gram535_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a285))).map Grid.toRows)
private def box17503_13_gram535_run40 : Option (Grid 11) := box17503_13_gram535_run40Rows.map Grid.ofRows
private theorem box17503_13_gram535_run40_eq : (box17503_13_gram535_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a285)) = box17503_13_gram535_run40 := by decide +kernel

private def box17503_13_gram535_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram535_run40.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276))).map Grid.toRows)
private def box17503_13_gram535_run48 : Option (Grid 11) := box17503_13_gram535_run48Rows.map Grid.ofRows
private theorem box17503_13_gram535_run48_eq : (box17503_13_gram535_run40.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042969276)) = box17503_13_gram535_run48 := by decide +kernel

private theorem box17503_13_gram535_run : box17503_13_gram534_left.bind (run row17503Orientation.signs 56 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a1938151a891835183a08153a8a083a3818031) = box17503_13_gram535_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a1938151a891835183a08153a8a083a3818031 box17503_13_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a19381 box17503_13_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a251 box17503_13_gram535_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a285 box17503_13_gram535_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a98051875087 box17503_13_gram535_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a285 box17503_13_gram535_run40_eq (box17503_13_gram535_run48_eq))))))

def box17503_13_gram535 : Tree 11 := .close 56 0xa94292a142a1a941a92121a042969276a28591a2978182a021a0a9809276a28591a29052725182a021a0a980518750879276a28550a2725182a042a021a0a28575a1904182a0518775a140a19781a2515187a0879183708387a187a575a1938151a891835183a08153a8a083a3818031
private theorem box17503_13_gram535_checked : box17503_13_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram535_run (by decide +kernel)

private def box17503_13_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram534_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_13_gram536_run0 : Option (Grid 11) := box17503_13_gram536_run0Rows.map Grid.ofRows
private theorem box17503_13_gram536_run0_eq : (box17503_13_gram534_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_13_gram536_run0 := by decide +kernel

private theorem box17503_13_gram536_run : box17503_13_gram534_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_13_gram536_run0 :=
  box17503_13_gram536_run0_eq

private def box17503_13_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram536_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram536_left : Option (Grid 11) := box17503_13_gram536_leftRows.map Grid.ofRows
private theorem box17503_13_gram536_left_eq : splitChild? row17503Orientation.signs box17503_13_gram536_run0 0 0 1 10 (64079977208826) false = box17503_13_gram536_left := by decide +kernel

private def box17503_13_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram536_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram536_right : Option (Grid 11) := box17503_13_gram536_rightRows.map Grid.ofRows
private theorem box17503_13_gram536_right_eq : splitChild? row17503Orientation.signs box17503_13_gram536_run0 0 0 1 10 (64079977208826) true = box17503_13_gram536_right := by decide +kernel

private def box17503_13_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram536_left.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_13_gram537_run0 : Option (Grid 11) := box17503_13_gram537_run0Rows.map Grid.ofRows
private theorem box17503_13_gram537_run0_eq : (box17503_13_gram536_left.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_13_gram537_run0 := by decide +kernel

private theorem box17503_13_gram537_run : box17503_13_gram536_left.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_13_gram537_run0 :=
  box17503_13_gram537_run0_eq

private def box17503_13_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram537_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram537_left : Option (Grid 11) := box17503_13_gram537_leftRows.map Grid.ofRows
private theorem box17503_13_gram537_left_eq : splitChild? row17503Orientation.signs box17503_13_gram537_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram537_left := by decide +kernel

private def box17503_13_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram537_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram537_right : Option (Grid 11) := box17503_13_gram537_rightRows.map Grid.ofRows
private theorem box17503_13_gram537_right_eq : splitChild? row17503Orientation.signs box17503_13_gram537_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram537_right := by decide +kernel

private def box17503_13_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram537_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_13_gram538_run0 : Option (Grid 11) := box17503_13_gram538_run0Rows.map Grid.ofRows
private theorem box17503_13_gram538_run0_eq : (box17503_13_gram537_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381)) = box17503_13_gram538_run0 := by decide +kernel

private theorem box17503_13_gram538_run : box17503_13_gram537_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381) = box17503_13_gram538_run0 :=
  box17503_13_gram538_run0_eq

private def box17503_13_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram538_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram538_left : Option (Grid 11) := box17503_13_gram538_leftRows.map Grid.ofRows
private theorem box17503_13_gram538_left_eq : splitChild? row17503Orientation.signs box17503_13_gram538_run0 0 0 1 8 (188213684013902) false = box17503_13_gram538_left := by decide +kernel

private def box17503_13_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram538_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram538_right : Option (Grid 11) := box17503_13_gram538_rightRows.map Grid.ofRows
private theorem box17503_13_gram538_right_eq : splitChild? row17503Orientation.signs box17503_13_gram538_run0 0 0 1 8 (188213684013902) true = box17503_13_gram538_right := by decide +kernel

private def box17503_13_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram538_left.bind (run row17503Orientation.signs 8 0x512021a99276a9819781a2517251215051a850a8a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram539_run0 : Option (Grid 11) := box17503_13_gram539_run0Rows.map Grid.ofRows
private theorem box17503_13_gram539_run0_eq : (box17503_13_gram538_left.bind (run row17503Orientation.signs 8 0x512021a99276a9819781a2517251215051a850a8a087918487a184a1a0818031)) = box17503_13_gram539_run0 := by decide +kernel

private def box17503_13_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram539_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9819781a25172512150))).map Grid.toRows)
private def box17503_13_gram539_run8 : Option (Grid 11) := box17503_13_gram539_run8Rows.map Grid.ofRows
private theorem box17503_13_gram539_run8_eq : (box17503_13_gram539_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9819781a25172512150)) = box17503_13_gram539_run8 := by decide +kernel

private theorem box17503_13_gram539_run : box17503_13_gram538_left.bind (run row17503Orientation.signs 16 0x512021a99276a9819781a2517251215051a850a8a087918487a184a1a0818031) = box17503_13_gram539_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a99276a9819781a2517251215051a850a8a087918487a184a1a0818031 box17503_13_gram539_run0_eq (box17503_13_gram539_run8_eq)

def box17503_13_gram539 : Tree 11 := .close 16 0x512021a99276a9819781a2517251215051a850a8a087918487a184a1a0818031
private theorem box17503_13_gram539_checked : box17503_13_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram538_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram539_run (by decide +kernel)

private def box17503_13_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram538_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381725182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram540_run0 : Option (Grid 11) := box17503_13_gram540_run0Rows.map Grid.ofRows
private theorem box17503_13_gram540_run0_eq : (box17503_13_gram538_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381725182a021a051a8918484a1a0818031)) = box17503_13_gram540_run0 := by decide +kernel

private def box17503_13_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram540_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381))).map Grid.toRows)
private def box17503_13_gram540_run8 : Option (Grid 11) := box17503_13_gram540_run8Rows.map Grid.ofRows
private theorem box17503_13_gram540_run8_eq : (box17503_13_gram540_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381)) = box17503_13_gram540_run8 := by decide +kernel

private def box17503_13_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram540_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a0))).map Grid.toRows)
private def box17503_13_gram540_run16 : Option (Grid 11) := box17503_13_gram540_run16Rows.map Grid.ofRows
private theorem box17503_13_gram540_run16_eq : (box17503_13_gram540_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a0)) = box17503_13_gram540_run16 := by decide +kernel

private def box17503_13_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram540_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285))).map Grid.toRows)
private def box17503_13_gram540_run24 : Option (Grid 11) := box17503_13_gram540_run24Rows.map Grid.ofRows
private theorem box17503_13_gram540_run24_eq : (box17503_13_gram540_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a042989276a285)) = box17503_13_gram540_run24 := by decide +kernel

private def box17503_13_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram540_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_13_gram540_run32 : Option (Grid 11) := box17503_13_gram540_run32Rows.map Grid.ofRows
private theorem box17503_13_gram540_run32_eq : (box17503_13_gram540_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_13_gram540_run32 := by decide +kernel

private theorem box17503_13_gram540_run : box17503_13_gram538_right.bind (run row17503Orientation.signs 33 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381725182a021a051a8918484a1a0818031) = box17503_13_gram540_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381725182a021a051a8918484a1a0818031 box17503_13_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381 box17503_13_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a0 box17503_13_gram540_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a251a92121a042989276a285 box17503_13_gram540_run24_eq (box17503_13_gram540_run32_eq))))

def box17503_13_gram540 : Tree 11 := .close 33 0xa94292a142a1a251a92121a042989276a285924391a242a1a2517251425182a021a032109276a285938454a1a98197814381725182a021a051a8918484a1a0818031
private theorem box17503_13_gram540_checked : box17503_13_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram538_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram540_run (by decide +kernel)

def box17503_13_gram538 : Tree 11 := .split 8 0x87a187a575a1a25151a8518353a8a381 1 8 (188213684013902) box17503_13_gram539 box17503_13_gram540
private theorem box17503_13_gram538_checked : box17503_13_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram537_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram538_run box17503_13_gram538_left_eq box17503_13_gram538_right_eq box17503_13_gram539_checked box17503_13_gram540_checked

private def box17503_13_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram537_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a08793845183708387a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram541_run0 : Option (Grid 11) := box17503_13_gram541_run0Rows.map Grid.ofRows
private theorem box17503_13_gram541_run0_eq : (box17503_13_gram537_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a08793845183708387a1438153a8918487a384a1a381a081)) = box17503_13_gram541_run0 := by decide +kernel

private def box17503_13_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram541_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a087938451837083))).map Grid.toRows)
private def box17503_13_gram541_run8 : Option (Grid 11) := box17503_13_gram541_run8Rows.map Grid.ofRows
private theorem box17503_13_gram541_run8_eq : (box17503_13_gram541_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a087938451837083)) = box17503_13_gram541_run8 := by decide +kernel

private def box17503_13_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram541_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram541_run16 : Option (Grid 11) := box17503_13_gram541_run16Rows.map Grid.ofRows
private theorem box17503_13_gram541_run16_eq : (box17503_13_gram541_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram541_run16 := by decide +kernel

private theorem box17503_13_gram541_run : box17503_13_gram537_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a08793845183708387a1438153a8918487a384a1a381a081) = box17503_13_gram541_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a08793845183708387a1438153a8918487a384a1a381a081 box17503_13_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a087938451837083 box17503_13_gram541_run8_eq (box17503_13_gram541_run16_eq))

private def box17503_13_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram541_run16 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram541_left : Option (Grid 11) := box17503_13_gram541_leftRows.map Grid.ofRows
private theorem box17503_13_gram541_left_eq : splitChild? row17503Orientation.signs box17503_13_gram541_run16 0 0 1 8 (188213684013902) false = box17503_13_gram541_left := by decide +kernel

private def box17503_13_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram541_run16 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram541_right : Option (Grid 11) := box17503_13_gram541_rightRows.map Grid.ofRows
private theorem box17503_13_gram541_right_eq : splitChild? row17503Orientation.signs box17503_13_gram541_run16 0 0 1 8 (188213684013902) true = box17503_13_gram541_right := by decide +kernel

private def box17503_13_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram541_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285a984918487a184a182a19781a081803121a0))).map Grid.toRows)
private def box17503_13_gram542_run0 : Option (Grid 11) := box17503_13_gram542_run0Rows.map Grid.ofRows
private theorem box17503_13_gram542_run0_eq : (box17503_13_gram541_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285a984918487a184a182a19781a081803121a0)) = box17503_13_gram542_run0 := by decide +kernel

private def box17503_13_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram542_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285a984))).map Grid.toRows)
private def box17503_13_gram542_run8 : Option (Grid 11) := box17503_13_gram542_run8Rows.map Grid.ofRows
private theorem box17503_13_gram542_run8_eq : (box17503_13_gram542_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285a984)) = box17503_13_gram542_run8 := by decide +kernel

private def box17503_13_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram542_run8.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_13_gram542_run16 : Option (Grid 11) := box17503_13_gram542_run16Rows.map Grid.ofRows
private theorem box17503_13_gram542_run16_eq : (box17503_13_gram542_run8.bind (run row17503Orientation.signs 1 0x9321)) = box17503_13_gram542_run16 := by decide +kernel

private theorem box17503_13_gram542_run : box17503_13_gram541_left.bind (run row17503Orientation.signs 17 0x932121a0321021a9a0879276a2857285a984918487a184a182a19781a081803121a0) = box17503_13_gram542_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x932121a0321021a9a0879276a2857285a984918487a184a182a19781a081803121a0 box17503_13_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x932121a0321021a9a0879276a2857285a984 box17503_13_gram542_run8_eq (box17503_13_gram542_run16_eq))

def box17503_13_gram542 : Tree 11 := .close 17 0x932121a0321021a9a0879276a2857285a984918487a184a182a19781a081803121a0
private theorem box17503_13_gram542_checked : box17503_13_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram541_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram542_run (by decide +kernel)

private def box17503_13_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram541_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a9819781725121a051a8a285918484a1a081803182a0))).map Grid.toRows)
private def box17503_13_gram543_run0 : Option (Grid 11) := box17503_13_gram543_run0Rows.map Grid.ofRows
private theorem box17503_13_gram543_run0_eq : (box17503_13_gram541_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a9819781725121a051a8a285918484a1a081803182a0)) = box17503_13_gram543_run0 := by decide +kernel

private def box17503_13_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram543_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a1a98197817251))).map Grid.toRows)
private def box17503_13_gram543_run8 : Option (Grid 11) := box17503_13_gram543_run8Rows.map Grid.ofRows
private theorem box17503_13_gram543_run8_eq : (box17503_13_gram543_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a1a98197817251)) = box17503_13_gram543_run8 := by decide +kernel

private theorem box17503_13_gram543_run : box17503_13_gram541_right.bind (run row17503Orientation.signs 15 0x9276976297a192a1a9819781725121a051a8a285918484a1a081803182a0) = box17503_13_gram543_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9276976297a192a1a9819781725121a051a8a285918484a1a081803182a0 box17503_13_gram543_run0_eq (box17503_13_gram543_run8_eq)

def box17503_13_gram543 : Tree 11 := .close 15 0x9276976297a192a1a9819781725121a051a8a285918484a1a081803182a0
private theorem box17503_13_gram543_checked : box17503_13_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram541_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram543_run (by decide +kernel)

def box17503_13_gram541 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a251918375a151a8a08793845183708387a1438153a8918487a384a1a381a081 1 8 (188213684013902) box17503_13_gram542 box17503_13_gram543
private theorem box17503_13_gram541_checked : box17503_13_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram537_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram541_run box17503_13_gram541_left_eq box17503_13_gram541_right_eq box17503_13_gram542_checked box17503_13_gram543_checked

def box17503_13_gram537 : Tree 11 := .split 2 0xa371a041 8 10 (-88835589508002) box17503_13_gram538 box17503_13_gram541
private theorem box17503_13_gram537_checked : box17503_13_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram536_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram537_run box17503_13_gram537_left_eq box17503_13_gram537_right_eq box17503_13_gram538_checked box17503_13_gram541_checked

private def box17503_13_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram536_right.bind (run row17503Orientation.signs 2 0xa041a371))).map Grid.toRows)
private def box17503_13_gram544_run0 : Option (Grid 11) := box17503_13_gram544_run0Rows.map Grid.ofRows
private theorem box17503_13_gram544_run0_eq : (box17503_13_gram536_right.bind (run row17503Orientation.signs 2 0xa041a371)) = box17503_13_gram544_run0 := by decide +kernel

private theorem box17503_13_gram544_run : box17503_13_gram536_right.bind (run row17503Orientation.signs 2 0xa041a371) = box17503_13_gram544_run0 :=
  box17503_13_gram544_run0_eq

private def box17503_13_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram544_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram544_left : Option (Grid 11) := box17503_13_gram544_leftRows.map Grid.ofRows
private theorem box17503_13_gram544_left_eq : splitChild? row17503Orientation.signs box17503_13_gram544_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram544_left := by decide +kernel

private def box17503_13_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram544_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram544_right : Option (Grid 11) := box17503_13_gram544_rightRows.map Grid.ofRows
private theorem box17503_13_gram544_right_eq : splitChild? row17503Orientation.signs box17503_13_gram544_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram544_right := by decide +kernel

private def box17503_13_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram544_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_13_gram545_run0 : Option (Grid 11) := box17503_13_gram545_run0Rows.map Grid.ofRows
private theorem box17503_13_gram545_run0_eq : (box17503_13_gram544_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_13_gram545_run0 := by decide +kernel

private theorem box17503_13_gram545_run : box17503_13_gram544_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_13_gram545_run0 :=
  box17503_13_gram545_run0_eq

private def box17503_13_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram545_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram545_left : Option (Grid 11) := box17503_13_gram545_leftRows.map Grid.ofRows
private theorem box17503_13_gram545_left_eq : splitChild? row17503Orientation.signs box17503_13_gram545_run0 0 0 1 8 (188213684013902) false = box17503_13_gram545_left := by decide +kernel

private def box17503_13_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram545_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram545_right : Option (Grid 11) := box17503_13_gram545_rightRows.map Grid.ofRows
private theorem box17503_13_gram545_right_eq : splitChild? row17503Orientation.signs box17503_13_gram545_run0 0 0 1 8 (188213684013902) true = box17503_13_gram545_right := by decide +kernel

private def box17503_13_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram545_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a087a175a1a981a25151a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram546_run0 : Option (Grid 11) := box17503_13_gram546_run0Rows.map Grid.ofRows
private theorem box17503_13_gram546_run0_eq : (box17503_13_gram545_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a087a175a1a981a25151a850a8918487a384a1a381a0818031)) = box17503_13_gram546_run0 := by decide +kernel

private def box17503_13_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram546_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a087a175a1a981a251))).map Grid.toRows)
private def box17503_13_gram546_run8 : Option (Grid 11) := box17503_13_gram546_run8Rows.map Grid.ofRows
private theorem box17503_13_gram546_run8_eq : (box17503_13_gram546_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a087a175a1a981a251)) = box17503_13_gram546_run8 := by decide +kernel

private def box17503_13_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram546_run8.bind (run row17503Orientation.signs 5 0x512021a99276a28597a1))).map Grid.toRows)
private def box17503_13_gram546_run16 : Option (Grid 11) := box17503_13_gram546_run16Rows.map Grid.ofRows
private theorem box17503_13_gram546_run16_eq : (box17503_13_gram546_run8.bind (run row17503Orientation.signs 5 0x512021a99276a28597a1)) = box17503_13_gram546_run16 := by decide +kernel

private theorem box17503_13_gram546_run : box17503_13_gram545_left.bind (run row17503Orientation.signs 21 0x512021a99276a28597a19781725182a021a087a175a1a981a25151a850a8918487a384a1a381a0818031) = box17503_13_gram546_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a99276a28597a19781725182a021a087a175a1a981a25151a850a8918487a384a1a381a0818031 box17503_13_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a28597a19781725182a021a087a175a1a981a251 box17503_13_gram546_run8_eq (box17503_13_gram546_run16_eq))

def box17503_13_gram546 : Tree 11 := .close 21 0x512021a99276a28597a19781725182a021a087a175a1a981a25151a850a8918487a384a1a381a0818031
private theorem box17503_13_gram546_checked : box17503_13_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram546_run (by decide +kernel)

private def box17503_13_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram545_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a851a850a89384918484a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram547_run0 : Option (Grid 11) := box17503_13_gram547_run0Rows.map Grid.ofRows
private theorem box17503_13_gram547_run0_eq : (box17503_13_gram545_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a851a850a89384918484a140a1a0818031)) = box17503_13_gram547_run0 := by decide +kernel

private def box17503_13_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a8))).map Grid.toRows)
private def box17503_13_gram547_run8 : Option (Grid 11) := box17503_13_gram547_run8Rows.map Grid.ofRows
private theorem box17503_13_gram547_run8_eq : (box17503_13_gram547_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a8)) = box17503_13_gram547_run8 := by decide +kernel

private def box17503_13_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a1))).map Grid.toRows)
private def box17503_13_gram547_run16 : Option (Grid 11) := box17503_13_gram547_run16Rows.map Grid.ofRows
private theorem box17503_13_gram547_run16_eq : (box17503_13_gram547_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a1)) = box17503_13_gram547_run16 := by decide +kernel

private def box17503_13_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a0))).map Grid.toRows)
private def box17503_13_gram547_run24 : Option (Grid 11) := box17503_13_gram547_run24Rows.map Grid.ofRows
private theorem box17503_13_gram547_run24_eq : (box17503_13_gram547_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a0)) = box17503_13_gram547_run24 := by decide +kernel

private def box17503_13_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a2859243))).map Grid.toRows)
private def box17503_13_gram547_run32 : Option (Grid 11) := box17503_13_gram547_run32Rows.map Grid.ofRows
private theorem box17503_13_gram547_run32_eq : (box17503_13_gram547_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a2859243)) = box17503_13_gram547_run32 := by decide +kernel

private def box17503_13_gram547_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1))).map Grid.toRows)
private def box17503_13_gram547_run40 : Option (Grid 11) := box17503_13_gram547_run40Rows.map Grid.ofRows
private theorem box17503_13_gram547_run40_eq : (box17503_13_gram547_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1)) = box17503_13_gram547_run40 := by decide +kernel

private def box17503_13_gram547_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a0))).map Grid.toRows)
private def box17503_13_gram547_run48 : Option (Grid 11) := box17503_13_gram547_run48Rows.map Grid.ofRows
private theorem box17503_13_gram547_run48_eq : (box17503_13_gram547_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859243976297a142a1725182a0)) = box17503_13_gram547_run48 := by decide +kernel

private def box17503_13_gram547_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram547_run48.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_13_gram547_run56 : Option (Grid 11) := box17503_13_gram547_run56Rows.map Grid.ofRows
private theorem box17503_13_gram547_run56_eq : (box17503_13_gram547_run48.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_13_gram547_run56 := by decide +kernel

private theorem box17503_13_gram547_run : box17503_13_gram545_right.bind (run row17503Orientation.signs 59 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a851a850a89384918484a140a1a0818031) = box17503_13_gram547_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a851a850a89384918484a140a1a0818031 box17503_13_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a8 box17503_13_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a1 box17503_13_gram547_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a0 box17503_13_gram547_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a2859243 box17503_13_gram547_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1 box17503_13_gram547_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a2859243976297a142a1725182a0 box17503_13_gram547_run48_eq (box17503_13_gram547_run56_eq)))))))

def box17503_13_gram547 : Tree 11 := .close 59 0x21a7219772969276a2859243976297a142a1725182a021a0a98032107296a2859243905242a1a251502182a021a032109276a285924342a1a251725182a021a03210a28582a021a0a251425121a093849084954375a154a190a14381a251a9419041215091a851a850a89384918484a140a1a0818031
private theorem box17503_13_gram547_checked : box17503_13_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram547_run (by decide +kernel)

def box17503_13_gram545 : Tree 11 := .split 3 0x518353a8a381 1 8 (188213684013902) box17503_13_gram546 box17503_13_gram547
private theorem box17503_13_gram545_checked : box17503_13_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram544_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram545_run box17503_13_gram545_left_eq box17503_13_gram545_right_eq box17503_13_gram546_checked box17503_13_gram547_checked

private def box17503_13_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram544_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_13_gram548_run0 : Option (Grid 11) := box17503_13_gram548_run0Rows.map Grid.ofRows
private theorem box17503_13_gram548_run0_eq : (box17503_13_gram544_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381)) = box17503_13_gram548_run0 := by decide +kernel

private theorem box17503_13_gram548_run : box17503_13_gram544_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381) = box17503_13_gram548_run0 :=
  box17503_13_gram548_run0_eq

private def box17503_13_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram548_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram548_left : Option (Grid 11) := box17503_13_gram548_leftRows.map Grid.ofRows
private theorem box17503_13_gram548_left_eq : splitChild? row17503Orientation.signs box17503_13_gram548_run0 0 0 1 8 (188213684013902) false = box17503_13_gram548_left := by decide +kernel

private def box17503_13_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram548_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram548_right : Option (Grid 11) := box17503_13_gram548_rightRows.map Grid.ofRows
private theorem box17503_13_gram548_right_eq : splitChild? row17503Orientation.signs box17503_13_gram548_run0 0 0 1 8 (188213684013902) true = box17503_13_gram548_right := by decide +kernel

private def box17503_13_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram548_left.bind (run row17503Orientation.signs 8 0x5081502121a0512021a9927697a1a9819781a2517251215051a850a8a0879184708387a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram549_run0 : Option (Grid 11) := box17503_13_gram549_run0Rows.map Grid.ofRows
private theorem box17503_13_gram549_run0_eq : (box17503_13_gram548_left.bind (run row17503Orientation.signs 8 0x5081502121a0512021a9927697a1a9819781a2517251215051a850a8a0879184708387a184a1a0818031)) = box17503_13_gram549_run0 := by decide +kernel

private def box17503_13_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram549_run0.bind (run row17503Orientation.signs 8 0x5081502121a0512021a9927697a1a9819781a2517251215051a8))).map Grid.toRows)
private def box17503_13_gram549_run8 : Option (Grid 11) := box17503_13_gram549_run8Rows.map Grid.ofRows
private theorem box17503_13_gram549_run8_eq : (box17503_13_gram549_run0.bind (run row17503Orientation.signs 8 0x5081502121a0512021a9927697a1a9819781a2517251215051a8)) = box17503_13_gram549_run8 := by decide +kernel

private def box17503_13_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram549_run8.bind (run row17503Orientation.signs 5 0x5081502121a0512021a9))).map Grid.toRows)
private def box17503_13_gram549_run16 : Option (Grid 11) := box17503_13_gram549_run16Rows.map Grid.ofRows
private theorem box17503_13_gram549_run16_eq : (box17503_13_gram549_run8.bind (run row17503Orientation.signs 5 0x5081502121a0512021a9)) = box17503_13_gram549_run16 := by decide +kernel

private theorem box17503_13_gram549_run : box17503_13_gram548_left.bind (run row17503Orientation.signs 21 0x5081502121a0512021a9927697a1a9819781a2517251215051a850a8a0879184708387a184a1a0818031) = box17503_13_gram549_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5081502121a0512021a9927697a1a9819781a2517251215051a850a8a0879184708387a184a1a0818031 box17503_13_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5081502121a0512021a9927697a1a9819781a2517251215051a8 box17503_13_gram549_run8_eq (box17503_13_gram549_run16_eq))

def box17503_13_gram549 : Tree 11 := .close 21 0x5081502121a0512021a9927697a1a9819781a2517251215051a850a8a0879184708387a184a1a0818031
private theorem box17503_13_gram549_checked : box17503_13_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram548_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram549_run (by decide +kernel)

private def box17503_13_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram548_right.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1a981438182a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram550_run0 : Option (Grid 11) := box17503_13_gram550_run0Rows.map Grid.ofRows
private theorem box17503_13_gram550_run0_eq : (box17503_13_gram548_right.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1a981438182a051a8918484a1a0818031)) = box17503_13_gram550_run0 := by decide +kernel

private def box17503_13_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram550_run0.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1))).map Grid.toRows)
private def box17503_13_gram550_run8 : Option (Grid 11) := box17503_13_gram550_run8Rows.map Grid.ofRows
private theorem box17503_13_gram550_run8_eq : (box17503_13_gram550_run0.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1)) = box17503_13_gram550_run8 := by decide +kernel

private def box17503_13_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram550_run8.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a2854251))).map Grid.toRows)
private def box17503_13_gram550_run16 : Option (Grid 11) := box17503_13_gram550_run16Rows.map Grid.ofRows
private theorem box17503_13_gram550_run16_eq : (box17503_13_gram550_run8.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a2854251)) = box17503_13_gram550_run16 := by decide +kernel

private def box17503_13_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram550_run16.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a0))).map Grid.toRows)
private def box17503_13_gram550_run24 : Option (Grid 11) := box17503_13_gram550_run24Rows.map Grid.ofRows
private theorem box17503_13_gram550_run24_eq : (box17503_13_gram550_run16.bind (run row17503Orientation.signs 8 0xa192a942429892769785954392a142a1725182a0)) = box17503_13_gram550_run24 := by decide +kernel

private def box17503_13_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram550_run24.bind (run row17503Orientation.signs 2 0xa192a942))).map Grid.toRows)
private def box17503_13_gram550_run32 : Option (Grid 11) := box17503_13_gram550_run32Rows.map Grid.ofRows
private theorem box17503_13_gram550_run32_eq : (box17503_13_gram550_run24.bind (run row17503Orientation.signs 2 0xa192a942)) = box17503_13_gram550_run32 := by decide +kernel

private theorem box17503_13_gram550_run : box17503_13_gram548_right.bind (run row17503Orientation.signs 34 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1a981438182a051a8918484a1a0818031) = box17503_13_gram550_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1a981438182a051a8918484a1a0818031 box17503_13_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1 box17503_13_gram550_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a2854251 box17503_13_gram550_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa192a942429892769785954392a142a1725182a0 box17503_13_gram550_run24_eq (box17503_13_gram550_run32_eq))))

def box17503_13_gram550 : Tree 11 := .close 34 0xa192a942429892769785954392a142a1725182a021a053a8a285a32182a021a0a285425182a021a0a28582a0a285938475a154a1a981438182a051a8918484a1a0818031
private theorem box17503_13_gram550_checked : box17503_13_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram550_run (by decide +kernel)

def box17503_13_gram548 : Tree 11 := .split 8 0x87a187a575a1a25151a8518353a8a381 1 8 (188213684013902) box17503_13_gram549 box17503_13_gram550
private theorem box17503_13_gram548_checked : box17503_13_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram548_run box17503_13_gram548_left_eq box17503_13_gram548_right_eq box17503_13_gram549_checked box17503_13_gram550_checked

def box17503_13_gram544 : Tree 11 := .split 2 0xa041a371 8 10 (-88835589508002) box17503_13_gram545 box17503_13_gram548
private theorem box17503_13_gram544_checked : box17503_13_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram536_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram544_run box17503_13_gram544_left_eq box17503_13_gram544_right_eq box17503_13_gram545_checked box17503_13_gram548_checked

def box17503_13_gram536 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (64079977208826) box17503_13_gram537 box17503_13_gram544
private theorem box17503_13_gram536_checked : box17503_13_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram536_run box17503_13_gram536_left_eq box17503_13_gram536_right_eq box17503_13_gram537_checked box17503_13_gram544_checked

def box17503_13_gram534 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram535 box17503_13_gram536
private theorem box17503_13_gram534_checked : box17503_13_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram534_run box17503_13_gram534_left_eq box17503_13_gram534_right_eq box17503_13_gram535_checked box17503_13_gram536_checked

private theorem box17503_13_gram551_run : box17503_13_gram533_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram533_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram533_right

private def box17503_13_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram533_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram551_left : Option (Grid 11) := box17503_13_gram551_leftRows.map Grid.ofRows
private theorem box17503_13_gram551_left_eq : splitChild? row17503Orientation.signs box17503_13_gram533_right 0 0 1 8 (176191523173517) false = box17503_13_gram551_left := by decide +kernel

private def box17503_13_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram533_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram551_right : Option (Grid 11) := box17503_13_gram551_rightRows.map Grid.ofRows
private theorem box17503_13_gram551_right_eq : splitChild? row17503Orientation.signs box17503_13_gram533_right 0 0 1 8 (176191523173517) true = box17503_13_gram551_right := by decide +kernel

private def box17503_13_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram551_left.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a3918351839381a08153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_13_gram552_run0 : Option (Grid 11) := box17503_13_gram552_run0Rows.map Grid.ofRows
private theorem box17503_13_gram552_run0_eq : (box17503_13_gram551_left.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a3918351839381a08153a8a08384a1a3818031)) = box17503_13_gram552_run0 := by decide +kernel

private def box17503_13_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram552_run0.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a39183))).map Grid.toRows)
private def box17503_13_gram552_run8 : Option (Grid 11) := box17503_13_gram552_run8Rows.map Grid.ofRows
private theorem box17503_13_gram552_run8_eq : (box17503_13_gram552_run0.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a39183)) = box17503_13_gram552_run8 := by decide +kernel

private def box17503_13_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram552_run8.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5))).map Grid.toRows)
private def box17503_13_gram552_run16 : Option (Grid 11) := box17503_13_gram552_run16Rows.map Grid.ofRows
private theorem box17503_13_gram552_run16_eq : (box17503_13_gram552_run8.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5)) = box17503_13_gram552_run16 := by decide +kernel

private def box17503_13_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram552_run16.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a1))).map Grid.toRows)
private def box17503_13_gram552_run24 : Option (Grid 11) := box17503_13_gram552_run24Rows.map Grid.ofRows
private theorem box17503_13_gram552_run24_eq : (box17503_13_gram552_run16.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a1)) = box17503_13_gram552_run24 := by decide +kernel

private def box17503_13_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram552_run24.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a0))).map Grid.toRows)
private def box17503_13_gram552_run32 : Option (Grid 11) := box17503_13_gram552_run32Rows.map Grid.ofRows
private theorem box17503_13_gram552_run32_eq : (box17503_13_gram552_run24.bind (run row17503Orientation.signs 8 0x721021a9927672859184a97475a184a174a19781a25184a082a021a0)) = box17503_13_gram552_run32 := by decide +kernel

private def box17503_13_gram552_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram552_run32.bind (run row17503Orientation.signs 6 0x721021a9927672859184a974))).map Grid.toRows)
private def box17503_13_gram552_run40 : Option (Grid 11) := box17503_13_gram552_run40Rows.map Grid.ofRows
private theorem box17503_13_gram552_run40_eq : (box17503_13_gram552_run32.bind (run row17503Orientation.signs 6 0x721021a9927672859184a974)) = box17503_13_gram552_run40 := by decide +kernel

private theorem box17503_13_gram552_run : box17503_13_gram551_left.bind (run row17503Orientation.signs 46 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a3918351839381a08153a8a08384a1a3818031) = box17503_13_gram552_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a3918351839381a08153a8a08384a1a3818031 box17503_13_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a39183 box17503_13_gram552_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5 box17503_13_gram552_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a1 box17503_13_gram552_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x721021a9927672859184a97475a184a174a19781a25184a082a021a0 box17503_13_gram552_run32_eq (box17503_13_gram552_run40_eq)))))

def box17503_13_gram552 : Tree 11 := .close 46 0x721021a9927672859184a97475a184a174a19781a25184a082a021a075a8a1875187a087a285708387a175a140a1748182a075a871a85187a08787a5918375a19381a25151a870a887a3918351839381a08153a8a08384a1a3818031
private theorem box17503_13_gram552_checked : box17503_13_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram551_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram552_run (by decide +kernel)

private def box17503_13_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram551_right.bind (run row17503Orientation.signs 3 0xa083a3818431))).map Grid.toRows)
private def box17503_13_gram553_run0 : Option (Grid 11) := box17503_13_gram553_run0Rows.map Grid.ofRows
private theorem box17503_13_gram553_run0_eq : (box17503_13_gram551_right.bind (run row17503Orientation.signs 3 0xa083a3818431)) = box17503_13_gram553_run0 := by decide +kernel

private theorem box17503_13_gram553_run : box17503_13_gram551_right.bind (run row17503Orientation.signs 3 0xa083a3818431) = box17503_13_gram553_run0 :=
  box17503_13_gram553_run0_eq

private def box17503_13_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram553_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram553_left : Option (Grid 11) := box17503_13_gram553_leftRows.map Grid.ofRows
private theorem box17503_13_gram553_left_eq : splitChild? row17503Orientation.signs box17503_13_gram553_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram553_left := by decide +kernel

private def box17503_13_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram553_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram553_right : Option (Grid 11) := box17503_13_gram553_rightRows.map Grid.ofRows
private theorem box17503_13_gram553_right_eq : splitChild? row17503Orientation.signs box17503_13_gram553_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram553_right := by decide +kernel

private def box17503_13_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram553_left.bind (run row17503Orientation.signs 8 0x438175a884a7a08787a1745187a575a154a151a8518353a884a1a081))).map Grid.toRows)
private def box17503_13_gram554_run0 : Option (Grid 11) := box17503_13_gram554_run0Rows.map Grid.ofRows
private theorem box17503_13_gram554_run0_eq : (box17503_13_gram553_left.bind (run row17503Orientation.signs 8 0x438175a884a7a08787a1745187a575a154a151a8518353a884a1a081)) = box17503_13_gram554_run0 := by decide +kernel

private def box17503_13_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram554_run0.bind (run row17503Orientation.signs 6 0x438175a884a7a08787a17451))).map Grid.toRows)
private def box17503_13_gram554_run8 : Option (Grid 11) := box17503_13_gram554_run8Rows.map Grid.ofRows
private theorem box17503_13_gram554_run8_eq : (box17503_13_gram554_run0.bind (run row17503Orientation.signs 6 0x438175a884a7a08787a17451)) = box17503_13_gram554_run8 := by decide +kernel

private theorem box17503_13_gram554_run : box17503_13_gram553_left.bind (run row17503Orientation.signs 14 0x438175a884a7a08787a1745187a575a154a151a8518353a884a1a081) = box17503_13_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x438175a884a7a08787a1745187a575a154a151a8518353a884a1a081 box17503_13_gram554_run0_eq (box17503_13_gram554_run8_eq)

private def box17503_13_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram554_run8 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram554_left : Option (Grid 11) := box17503_13_gram554_leftRows.map Grid.ofRows
private theorem box17503_13_gram554_left_eq : splitChild? row17503Orientation.signs box17503_13_gram554_run8 0 0 1 10 (64079977208826) false = box17503_13_gram554_left := by decide +kernel

private def box17503_13_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram554_run8 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram554_right : Option (Grid 11) := box17503_13_gram554_rightRows.map Grid.ofRows
private theorem box17503_13_gram554_right_eq : splitChild? row17503Orientation.signs box17503_13_gram554_run8 0 0 1 10 (64079977208826) true = box17503_13_gram554_right := by decide +kernel

private def box17503_13_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram554_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187a08793849184708387a175a184a1a251))).map Grid.toRows)
private def box17503_13_gram555_run0 : Option (Grid 11) := box17503_13_gram555_run0Rows.map Grid.ofRows
private theorem box17503_13_gram555_run0_eq : (box17503_13_gram554_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187a08793849184708387a175a184a1a251)) = box17503_13_gram555_run0 := by decide +kernel

private def box17503_13_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram555_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187))).map Grid.toRows)
private def box17503_13_gram555_run8 : Option (Grid 11) := box17503_13_gram555_run8Rows.map Grid.ofRows
private theorem box17503_13_gram555_run8_eq : (box17503_13_gram555_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187)) = box17503_13_gram555_run8 := by decide +kernel

private def box17503_13_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram555_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a1))).map Grid.toRows)
private def box17503_13_gram555_run16 : Option (Grid 11) := box17503_13_gram555_run16Rows.map Grid.ofRows
private theorem box17503_13_gram555_run16_eq : (box17503_13_gram555_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a1)) = box17503_13_gram555_run16 := by decide +kernel

private def box17503_13_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram555_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a1))).map Grid.toRows)
private def box17503_13_gram555_run24 : Option (Grid 11) := box17503_13_gram555_run24Rows.map Grid.ofRows
private theorem box17503_13_gram555_run24_eq : (box17503_13_gram555_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a921972121a092767285a97475a1)) = box17503_13_gram555_run24 := by decide +kernel

private def box17503_13_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram555_run24.bind (run row17503Orientation.signs 4 0x976297a192a1a251))).map Grid.toRows)
private def box17503_13_gram555_run32 : Option (Grid 11) := box17503_13_gram555_run32Rows.map Grid.ofRows
private theorem box17503_13_gram555_run32_eq : (box17503_13_gram555_run24.bind (run row17503Orientation.signs 4 0x976297a192a1a251)) = box17503_13_gram555_run32 := by decide +kernel

private theorem box17503_13_gram555_run : box17503_13_gram554_left.bind (run row17503Orientation.signs 36 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187a08793849184708387a175a184a1a251) = box17503_13_gram555_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187a08793849184708387a175a184a1a251 box17503_13_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187 box17503_13_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a1 box17503_13_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a1a2517251a921972121a092767285a97475a1 box17503_13_gram555_run24_eq (box17503_13_gram555_run32_eq))))

def box17503_13_gram555 : Tree 11 := .close 36 0x976297a192a1a2517251a921972121a092767285a97475a19781a25182a021a051879183a08375a174a1a371a25121a071a851a8a3875187a08793849184708387a175a184a1a251
private theorem box17503_13_gram555_checked : box17503_13_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram555_run (by decide +kernel)

private def box17503_13_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram554_right.bind (run row17503Orientation.signs 4 0x91839384918484a1))).map Grid.toRows)
private def box17503_13_gram556_run0 : Option (Grid 11) := box17503_13_gram556_run0Rows.map Grid.ofRows
private theorem box17503_13_gram556_run0_eq : (box17503_13_gram554_right.bind (run row17503Orientation.signs 4 0x91839384918484a1)) = box17503_13_gram556_run0 := by decide +kernel

private theorem box17503_13_gram556_run : box17503_13_gram554_right.bind (run row17503Orientation.signs 4 0x91839384918484a1) = box17503_13_gram556_run0 :=
  box17503_13_gram556_run0_eq

private def box17503_13_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram556_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram556_left : Option (Grid 11) := box17503_13_gram556_leftRows.map Grid.ofRows
private theorem box17503_13_gram556_left_eq : splitChild? row17503Orientation.signs box17503_13_gram556_run0 0 0 1 8 (188213684013902) false = box17503_13_gram556_left := by decide +kernel

private def box17503_13_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram556_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram556_right : Option (Grid 11) := box17503_13_gram556_rightRows.map Grid.ofRows
private theorem box17503_13_gram556_right_eq : splitChild? row17503Orientation.signs box17503_13_gram556_run0 0 0 1 8 (188213684013902) true = box17503_13_gram556_right := by decide +kernel

private def box17503_13_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram556_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_13_gram557_run0 : Option (Grid 11) := box17503_13_gram557_run0Rows.map Grid.ofRows
private theorem box17503_13_gram557_run0_eq : (box17503_13_gram556_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a08791849183708387a184a19381a0818031)) = box17503_13_gram557_run0 := by decide +kernel

private def box17503_13_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram557_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a087))).map Grid.toRows)
private def box17503_13_gram557_run8 : Option (Grid 11) := box17503_13_gram557_run8Rows.map Grid.ofRows
private theorem box17503_13_gram557_run8_eq : (box17503_13_gram557_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a087)) = box17503_13_gram557_run8 := by decide +kernel

private def box17503_13_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram557_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a251))).map Grid.toRows)
private def box17503_13_gram557_run16 : Option (Grid 11) := box17503_13_gram557_run16Rows.map Grid.ofRows
private theorem box17503_13_gram557_run16_eq : (box17503_13_gram557_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927674a192a142a1a9819781a251)) = box17503_13_gram557_run16 := by decide +kernel

private def box17503_13_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram557_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_13_gram557_run24 : Option (Grid 11) := box17503_13_gram557_run24Rows.map Grid.ofRows
private theorem box17503_13_gram557_run24_eq : (box17503_13_gram557_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_13_gram557_run24 := by decide +kernel

private theorem box17503_13_gram557_run : box17503_13_gram556_left.bind (run row17503Orientation.signs 27 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a08791849183708387a184a19381a0818031) = box17503_13_gram557_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a08791849183708387a184a19381a0818031 box17503_13_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a087 box17503_13_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a77296927674a192a142a1a9819781a251 box17503_13_gram557_run16_eq (box17503_13_gram557_run24_eq)))

def box17503_13_gram557 : Tree 11 := .close 27 0x429882a742a77296927674a192a142a1a9819781a25172514251215075a871a851a850a8a08791849183708387a184a19381a0818031
private theorem box17503_13_gram557_checked : box17503_13_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram556_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram557_run (by decide +kernel)

private def box17503_13_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram556_right.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a870a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram558_run0 : Option (Grid 11) := box17503_13_gram558_run0Rows.map Grid.ofRows
private theorem box17503_13_gram558_run0_eq : (box17503_13_gram556_right.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a870a850a89384918484a14381a0818031)) = box17503_13_gram558_run0 := by decide +kernel

private def box17503_13_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram558_run0.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a8))).map Grid.toRows)
private def box17503_13_gram558_run8 : Option (Grid 11) := box17503_13_gram558_run8Rows.map Grid.ofRows
private theorem box17503_13_gram558_run8_eq : (box17503_13_gram558_run0.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a8)) = box17503_13_gram558_run8 := by decide +kernel

private def box17503_13_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram558_run8.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a0))).map Grid.toRows)
private def box17503_13_gram558_run16 : Option (Grid 11) := box17503_13_gram558_run16Rows.map Grid.ofRows
private theorem box17503_13_gram558_run16_eq : (box17503_13_gram558_run8.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a0)) = box17503_13_gram558_run16 := by decide +kernel

private def box17503_13_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram558_run16.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276))).map Grid.toRows)
private def box17503_13_gram558_run24 : Option (Grid 11) := box17503_13_gram558_run24Rows.map Grid.ofRows
private theorem box17503_13_gram558_run24_eq : (box17503_13_gram558_run16.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121a0512021a99276)) = box17503_13_gram558_run24 := by decide +kernel

private def box17503_13_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram558_run24.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_13_gram558_run32 : Option (Grid 11) := box17503_13_gram558_run32Rows.map Grid.ofRows
private theorem box17503_13_gram558_run32_eq : (box17503_13_gram558_run24.bind (run row17503Orientation.signs 1 0xa291)) = box17503_13_gram558_run32 := by decide +kernel

private theorem box17503_13_gram558_run : box17503_13_gram556_right.bind (run row17503Orientation.signs 33 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a870a850a89384918484a14381a0818031) = box17503_13_gram558_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a870a850a89384918484a14381a0818031 box17503_13_gram558_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a8 box17503_13_gram558_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a0 box17503_13_gram558_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a951a251a921952121a0512021a99276 box17503_13_gram558_run24_eq (box17503_13_gram558_run32_eq))))

def box17503_13_gram558 : Tree 11 := .close 33 0xa291a951a251a921952121a0512021a99276a285728597a192a19781a251a94182a021a050a8a087918375a1a251215051a870a850a89384918484a14381a0818031
private theorem box17503_13_gram558_checked : box17503_13_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram556_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram558_run (by decide +kernel)

def box17503_13_gram556 : Tree 11 := .split 4 0x91839384918484a1 1 8 (188213684013902) box17503_13_gram557 box17503_13_gram558
private theorem box17503_13_gram556_checked : box17503_13_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram554_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram556_run box17503_13_gram556_left_eq box17503_13_gram556_right_eq box17503_13_gram557_checked box17503_13_gram558_checked

def box17503_13_gram554 : Tree 11 := .split 14 0x438175a884a7a08787a1745187a575a154a151a8518353a884a1a081 1 10 (64079977208826) box17503_13_gram555 box17503_13_gram556
private theorem box17503_13_gram554_checked : box17503_13_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram553_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram554_run box17503_13_gram554_left_eq box17503_13_gram554_right_eq box17503_13_gram555_checked box17503_13_gram556_checked

private def box17503_13_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram553_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a887a575a154a151a8518353a884a1a081))).map Grid.toRows)
private def box17503_13_gram559_run0 : Option (Grid 11) := box17503_13_gram559_run0Rows.map Grid.ofRows
private theorem box17503_13_gram559_run0_eq : (box17503_13_gram553_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a887a575a154a151a8518353a884a1a081)) = box17503_13_gram559_run0 := by decide +kernel

private def box17503_13_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a8))).map Grid.toRows)
private def box17503_13_gram559_run8 : Option (Grid 11) := box17503_13_gram559_run8Rows.map Grid.ofRows
private theorem box17503_13_gram559_run8_eq : (box17503_13_gram559_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a8)) = box17503_13_gram559_run8 := by decide +kernel

private def box17503_13_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a8))).map Grid.toRows)
private def box17503_13_gram559_run16 : Option (Grid 11) := box17503_13_gram559_run16Rows.map Grid.ofRows
private theorem box17503_13_gram559_run16_eq : (box17503_13_gram559_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a8)) = box17503_13_gram559_run16 := by decide +kernel

private def box17503_13_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184))).map Grid.toRows)
private def box17503_13_gram559_run24 : Option (Grid 11) := box17503_13_gram559_run24Rows.map Grid.ofRows
private theorem box17503_13_gram559_run24_eq : (box17503_13_gram559_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184)) = box17503_13_gram559_run24 := by decide +kernel

private def box17503_13_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187))).map Grid.toRows)
private def box17503_13_gram559_run32 : Option (Grid 11) := box17503_13_gram559_run32Rows.map Grid.ofRows
private theorem box17503_13_gram559_run32_eq : (box17503_13_gram559_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251425121a09781a25121a05187)) = box17503_13_gram559_run32 := by decide +kernel

private def box17503_13_gram559_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram559_run40 : Option (Grid 11) := box17503_13_gram559_run40Rows.map Grid.ofRows
private theorem box17503_13_gram559_run40_eq : (box17503_13_gram559_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram559_run40 := by decide +kernel

private theorem box17503_13_gram559_run : box17503_13_gram553_right.bind (run row17503Orientation.signs 43 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a887a575a154a151a8518353a884a1a081) = box17503_13_gram559_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a887a575a154a151a8518353a884a1a081 box17503_13_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a8 box17503_13_gram559_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a8 box17503_13_gram559_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184 box17503_13_gram559_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a251425121a09781a25121a05187 box17503_13_gram559_run32_eq (box17503_13_gram559_run40_eq)))))

private def box17503_13_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram559_run40 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram559_left : Option (Grid 11) := box17503_13_gram559_leftRows.map Grid.ofRows
private theorem box17503_13_gram559_left_eq : splitChild? row17503Orientation.signs box17503_13_gram559_run40 0 0 1 10 (64079977208826) false = box17503_13_gram559_left := by decide +kernel

private def box17503_13_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram559_run40 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram559_right : Option (Grid 11) := box17503_13_gram559_rightRows.map Grid.ofRows
private theorem box17503_13_gram559_right_eq : splitChild? row17503Orientation.signs box17503_13_gram559_run40 0 0 1 10 (64079977208826) true = box17503_13_gram559_right := by decide +kernel

private def box17503_13_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_left.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a08792767285708387a175a1a25182a021a0))).map Grid.toRows)
private def box17503_13_gram560_run0 : Option (Grid 11) := box17503_13_gram560_run0Rows.map Grid.ofRows
private theorem box17503_13_gram560_run0_eq : (box17503_13_gram559_left.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a08792767285708387a175a1a25182a021a0)) = box17503_13_gram560_run0 := by decide +kernel

private def box17503_13_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram560_run0.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a087))).map Grid.toRows)
private def box17503_13_gram560_run8 : Option (Grid 11) := box17503_13_gram560_run8Rows.map Grid.ofRows
private theorem box17503_13_gram560_run8_eq : (box17503_13_gram560_run0.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a087)) = box17503_13_gram560_run8 := by decide +kernel

private def box17503_13_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram560_run8.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a03210))).map Grid.toRows)
private def box17503_13_gram560_run16 : Option (Grid 11) := box17503_13_gram560_run16Rows.map Grid.ofRows
private theorem box17503_13_gram560_run16_eq : (box17503_13_gram560_run8.bind (run row17503Orientation.signs 8 0x819491849183934284a142a13271a251725121a03210)) = box17503_13_gram560_run16 := by decide +kernel

private def box17503_13_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram560_run16.bind (run row17503Orientation.signs 3 0x819491849183))).map Grid.toRows)
private def box17503_13_gram560_run24 : Option (Grid 11) := box17503_13_gram560_run24Rows.map Grid.ofRows
private theorem box17503_13_gram560_run24_eq : (box17503_13_gram560_run16.bind (run row17503Orientation.signs 3 0x819491849183)) = box17503_13_gram560_run24 := by decide +kernel

private theorem box17503_13_gram560_run : box17503_13_gram559_left.bind (run row17503Orientation.signs 27 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a08792767285708387a175a1a25182a021a0) = box17503_13_gram560_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a08792767285708387a175a1a25182a021a0 box17503_13_gram560_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a087 box17503_13_gram560_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x819491849183934284a142a13271a251725121a03210 box17503_13_gram560_run16_eq (box17503_13_gram560_run24_eq)))

def box17503_13_gram560 : Tree 11 := .close 27 0x819491849183934284a142a13271a251725121a0321075a871a851a843a781a7a3875187a08792767285708387a175a1a25182a021a0
private theorem box17503_13_gram560_checked : box17503_13_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram559_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram560_run (by decide +kernel)

private def box17503_13_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram559_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7a28593849184a08384a174a1a37182a0))).map Grid.toRows)
private def box17503_13_gram561_run0 : Option (Grid 11) := box17503_13_gram561_run0Rows.map Grid.ofRows
private theorem box17503_13_gram561_run0_eq : (box17503_13_gram559_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7a28593849184a08384a174a1a37182a0)) = box17503_13_gram561_run0 := by decide +kernel

private def box17503_13_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram561_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7))).map Grid.toRows)
private def box17503_13_gram561_run8 : Option (Grid 11) := box17503_13_gram561_run8Rows.map Grid.ofRows
private theorem box17503_13_gram561_run8_eq : (box17503_13_gram561_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7)) = box17503_13_gram561_run8 := by decide +kernel

private def box17503_13_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram561_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285))).map Grid.toRows)
private def box17503_13_gram561_run16 : Option (Grid 11) := box17503_13_gram561_run16Rows.map Grid.ofRows
private theorem box17503_13_gram561_run16_eq : (box17503_13_gram561_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285)) = box17503_13_gram561_run16 := by decide +kernel

private def box17503_13_gram561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram561_run16.bind (run row17503Orientation.signs 3 0x219772969276))).map Grid.toRows)
private def box17503_13_gram561_run24 : Option (Grid 11) := box17503_13_gram561_run24Rows.map Grid.ofRows
private theorem box17503_13_gram561_run24_eq : (box17503_13_gram561_run16.bind (run row17503Orientation.signs 3 0x219772969276)) = box17503_13_gram561_run24 := by decide +kernel

private theorem box17503_13_gram561_run : box17503_13_gram559_right.bind (run row17503Orientation.signs 27 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7a28593849184a08384a174a1a37182a0) = box17503_13_gram561_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7a28593849184a08384a174a1a37182a0 box17503_13_gram561_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7 box17503_13_gram561_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21977296927697a491a492a1a92121a09276a2857285 box17503_13_gram561_run16_eq (box17503_13_gram561_run24_eq)))

def box17503_13_gram561 : Tree 11 := .close 27 0x21977296927697a491a492a1a92121a09276a28572859184a974918375a1978182a051a884a7a28593849184a08384a174a1a37182a0
private theorem box17503_13_gram561_checked : box17503_13_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram559_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram561_run (by decide +kernel)

def box17503_13_gram559 : Tree 11 := .split 43 0xa28582a0a28582a0a251425121a09781a25121a05187918375a1a25121a05187a08793849184a08375a14381a371a251703175a871a884a7a387518787a174a1745171a870a887a575a154a151a8518353a884a1a081 1 10 (64079977208826) box17503_13_gram560 box17503_13_gram561
private theorem box17503_13_gram559_checked : box17503_13_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram553_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram559_run box17503_13_gram559_left_eq box17503_13_gram559_right_eq box17503_13_gram560_checked box17503_13_gram561_checked

def box17503_13_gram553 : Tree 11 := .split 3 0xa083a3818431 8 10 (-64079977208828) box17503_13_gram554 box17503_13_gram559
private theorem box17503_13_gram553_checked : box17503_13_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram551_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram553_run box17503_13_gram553_left_eq box17503_13_gram553_right_eq box17503_13_gram554_checked box17503_13_gram559_checked

def box17503_13_gram551 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram552 box17503_13_gram553
private theorem box17503_13_gram551_checked : box17503_13_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram551_run box17503_13_gram551_left_eq box17503_13_gram551_right_eq box17503_13_gram552_checked box17503_13_gram553_checked

def box17503_13_gram533 : Tree 11 := .split 0 0x0 8 10 (-76457783358415) box17503_13_gram534 box17503_13_gram551
theorem box17503_13_gram533_checked : box17503_13_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram533_run box17503_13_gram533_left_eq box17503_13_gram533_right_eq box17503_13_gram534_checked box17503_13_gram551_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

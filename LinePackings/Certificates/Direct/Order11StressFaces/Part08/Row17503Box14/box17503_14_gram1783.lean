module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1765_right.bind (run row17503Orientation.signs 2 0xa9419031))).map Grid.toRows)
private def box17503_14_gram1783_run0 : Option (Grid 11) := box17503_14_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1783_run0_eq : (box17503_14_gram1765_right.bind (run row17503Orientation.signs 2 0xa9419031)) = box17503_14_gram1783_run0 := by decide +kernel

private theorem box17503_14_gram1783_run : box17503_14_gram1765_right.bind (run row17503Orientation.signs 2 0xa9419031) = box17503_14_gram1783_run0 :=
  box17503_14_gram1783_run0_eq

private def box17503_14_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1783_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1783_left : Option (Grid 11) := box17503_14_gram1783_leftRows.map Grid.ofRows
private theorem box17503_14_gram1783_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1783_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1783_left := by decide +kernel

private def box17503_14_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1783_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1783_right : Option (Grid 11) := box17503_14_gram1783_rightRows.map Grid.ofRows
private theorem box17503_14_gram1783_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1783_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1783_right := by decide +kernel

private def box17503_14_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1783_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1784_run0 : Option (Grid 11) := box17503_14_gram1784_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1784_run0_eq : (box17503_14_gram1783_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031)) = box17503_14_gram1784_run0 := by decide +kernel

private def box17503_14_gram1784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1784_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_14_gram1784_run8 : Option (Grid 11) := box17503_14_gram1784_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1784_run8_eq : (box17503_14_gram1784_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_14_gram1784_run8 := by decide +kernel

private theorem box17503_14_gram1784_run : box17503_14_gram1783_left.bind (run row17503Orientation.signs 9 0x954354a1438153a851a884a1a38193818031) = box17503_14_gram1784_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1438153a851a884a1a38193818031 box17503_14_gram1784_run0_eq (box17503_14_gram1784_run8_eq)

private def box17503_14_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1784_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1784_left : Option (Grid 11) := box17503_14_gram1784_leftRows.map Grid.ofRows
private theorem box17503_14_gram1784_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1784_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1784_left := by decide +kernel

private def box17503_14_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1784_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1784_right : Option (Grid 11) := box17503_14_gram1784_rightRows.map Grid.ofRows
private theorem box17503_14_gram1784_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1784_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1784_right := by decide +kernel

private def box17503_14_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1784_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a14381a251215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1785_run0 : Option (Grid 11) := box17503_14_gram1785_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1785_run0_eq : (box17503_14_gram1784_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a14381a251215051a850a884a1a381a081)) = box17503_14_gram1785_run0 := by decide +kernel

private def box17503_14_gram1785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1785_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a1))).map Grid.toRows)
private def box17503_14_gram1785_run8 : Option (Grid 11) := box17503_14_gram1785_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1785_run8_eq : (box17503_14_gram1785_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a1)) = box17503_14_gram1785_run8 := by decide +kernel

private def box17503_14_gram1785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1785_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8))).map Grid.toRows)
private def box17503_14_gram1785_run16 : Option (Grid 11) := box17503_14_gram1785_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1785_run16_eq : (box17503_14_gram1785_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8)) = box17503_14_gram1785_run16 := by decide +kernel

private def box17503_14_gram1785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1785_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1785_run24 : Option (Grid 11) := box17503_14_gram1785_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1785_run24_eq : (box17503_14_gram1785_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_14_gram1785_run24 := by decide +kernel

private theorem box17503_14_gram1785_run : box17503_14_gram1784_left.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a14381a251215051a850a884a1a381a081) = box17503_14_gram1785_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a14381a251215051a850a884a1a381a081 box17503_14_gram1785_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a1 box17503_14_gram1785_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8 box17503_14_gram1785_run16_eq (box17503_14_gram1785_run24_eq)))

private def box17503_14_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1785_run24 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1785_left : Option (Grid 11) := box17503_14_gram1785_leftRows.map Grid.ofRows
private theorem box17503_14_gram1785_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1785_run24 0 0 8 10 (-58890198315323) false = box17503_14_gram1785_left := by decide +kernel

private def box17503_14_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1785_run24 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1785_right : Option (Grid 11) := box17503_14_gram1785_rightRows.map Grid.ofRows
private theorem box17503_14_gram1785_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1785_run24 0 0 8 10 (-58890198315323) true = box17503_14_gram1785_right := by decide +kernel

private def box17503_14_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1785_left.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1786_run0 : Option (Grid 11) := box17503_14_gram1786_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run0_eq : (box17503_14_gram1785_left.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081)) = box17503_14_gram1786_run0 := by decide +kernel

private def box17503_14_gram1786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1786_run8 : Option (Grid 11) := box17503_14_gram1786_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run8_eq : (box17503_14_gram1786_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a8)) = box17503_14_gram1786_run8 := by decide +kernel

private def box17503_14_gram1786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381))).map Grid.toRows)
private def box17503_14_gram1786_run16 : Option (Grid 11) := box17503_14_gram1786_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run16_eq : (box17503_14_gram1786_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381)) = box17503_14_gram1786_run16 := by decide +kernel

private def box17503_14_gram1786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a8))).map Grid.toRows)
private def box17503_14_gram1786_run24 : Option (Grid 11) := box17503_14_gram1786_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run24_eq : (box17503_14_gram1786_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a8)) = box17503_14_gram1786_run24 := by decide +kernel

private def box17503_14_gram1786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a29842984098829591849052))).map Grid.toRows)
private def box17503_14_gram1786_run32 : Option (Grid 11) := box17503_14_gram1786_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run32_eq : (box17503_14_gram1786_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0a9809140a29842984098829591849052)) = box17503_14_gram1786_run32 := by decide +kernel

private def box17503_14_gram1786_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0))).map Grid.toRows)
private def box17503_14_gram1786_run40 : Option (Grid 11) := box17503_14_gram1786_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run40_eq : (box17503_14_gram1786_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a2514251a941a04121a0)) = box17503_14_gram1786_run40 := by decide +kernel

private def box17503_14_gram1786_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1786_run40.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_14_gram1786_run48 : Option (Grid 11) := box17503_14_gram1786_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1786_run48_eq : (box17503_14_gram1786_run40.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_14_gram1786_run48 := by decide +kernel

private theorem box17503_14_gram1786_run : box17503_14_gram1785_left.bind (run row17503Orientation.signs 50 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081) = box17503_14_gram1786_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081 box17503_14_gram1786_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a8 box17503_14_gram1786_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381 box17503_14_gram1786_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a8 box17503_14_gram1786_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504292a190a150a1a2514251a941a04121a0a9809140a29842984098829591849052 box17503_14_gram1786_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504292a190a150a1a2514251a941a04121a0 box17503_14_gram1786_run40_eq (box17503_14_gram1786_run48_eq))))))

def box17503_14_gram1786 : Tree 11 := .close 50 0x9052504292a190a150a1a2514251a941a04121a0a9809140a2984298409882959184905292a140a1a941a04184909180913095a84098a94390435043905254a192a14381a25182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081
private theorem box17503_14_gram1786_checked : box17503_14_gram1786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1785_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1786_run (by decide +kernel)

private def box17503_14_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1785_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1787_run0 : Option (Grid 11) := box17503_14_gram1787_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1787_run0_eq : (box17503_14_gram1785_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram1787_run0 := by decide +kernel

private def box17503_14_gram1787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1787_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram1787_run8 : Option (Grid 11) := box17503_14_gram1787_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1787_run8_eq : (box17503_14_gram1787_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8)) = box17503_14_gram1787_run8 := by decide +kernel

private def box17503_14_gram1787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1787_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251))).map Grid.toRows)
private def box17503_14_gram1787_run16 : Option (Grid 11) := box17503_14_gram1787_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1787_run16_eq : (box17503_14_gram1787_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251)) = box17503_14_gram1787_run16 := by decide +kernel

private def box17503_14_gram1787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1787_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a9809140214091304298))).map Grid.toRows)
private def box17503_14_gram1787_run24 : Option (Grid 11) := box17503_14_gram1787_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1787_run24_eq : (box17503_14_gram1787_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a941a041a9809140214091304298)) = box17503_14_gram1787_run24 := by decide +kernel

private def box17503_14_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1787_run24.bind (run row17503Orientation.signs 4 0x1053509292a190a1))).map Grid.toRows)
private def box17503_14_gram1787_run32 : Option (Grid 11) := box17503_14_gram1787_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1787_run32_eq : (box17503_14_gram1787_run24.bind (run row17503Orientation.signs 4 0x1053509292a190a1)) = box17503_14_gram1787_run32 := by decide +kernel

private theorem box17503_14_gram1787_run : box17503_14_gram1785_right.bind (run row17503Orientation.signs 36 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram1787_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8a2859184a94384a140a1a381a08182a0 box17503_14_gram1787_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8 box17503_14_gram1787_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251 box17503_14_gram1787_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x1053509292a190a150a1a941a041a9809140214091304298 box17503_14_gram1787_run24_eq (box17503_14_gram1787_run32_eq))))

def box17503_14_gram1787 : Tree 11 := .close 36 0x1053509292a190a150a1a941a041a980914021409130429840988295a28592859043905292a1a251425182a021a095a893a853a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram1787_checked : box17503_14_gram1787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1785_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1787_run (by decide +kernel)

def box17503_14_gram1785 : Tree 11 := .split 29 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a28582a0a943a25121a0a25121a054a14381a251215051a850a884a1a381a081 8 10 (-58890198315323) box17503_14_gram1786 box17503_14_gram1787
private theorem box17503_14_gram1785_checked : box17503_14_gram1785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1784_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1785_run box17503_14_gram1785_left_eq box17503_14_gram1785_right_eq box17503_14_gram1786_checked box17503_14_gram1787_checked

private def box17503_14_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1784_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438191a484a1a381))).map Grid.toRows)
private def box17503_14_gram1788_run0 : Option (Grid 11) := box17503_14_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1788_run0_eq : (box17503_14_gram1784_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438191a484a1a381)) = box17503_14_gram1788_run0 := by decide +kernel

private theorem box17503_14_gram1788_run : box17503_14_gram1784_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438191a484a1a381) = box17503_14_gram1788_run0 :=
  box17503_14_gram1788_run0_eq

private def box17503_14_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1788_run0 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1788_left : Option (Grid 11) := box17503_14_gram1788_leftRows.map Grid.ofRows
private theorem box17503_14_gram1788_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1788_run0 0 0 8 10 (-58890198315323) false = box17503_14_gram1788_left := by decide +kernel

private def box17503_14_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1788_run0 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1788_right : Option (Grid 11) := box17503_14_gram1788_rightRows.map Grid.ofRows
private theorem box17503_14_gram1788_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1788_run0 0 0 8 10 (-58890198315323) true = box17503_14_gram1788_right := by decide +kernel

private def box17503_14_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1788_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1789_run0 : Option (Grid 11) := box17503_14_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run0_eq : (box17503_14_gram1788_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_14_gram1789_run0 := by decide +kernel

private def box17503_14_gram1789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a8))).map Grid.toRows)
private def box17503_14_gram1789_run8 : Option (Grid 11) := box17503_14_gram1789_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run8_eq : (box17503_14_gram1789_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a8)) = box17503_14_gram1789_run8 := by decide +kernel

private def box17503_14_gram1789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a943904350439052))).map Grid.toRows)
private def box17503_14_gram1789_run16 : Option (Grid 11) := box17503_14_gram1789_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run16_eq : (box17503_14_gram1789_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a943904350439052)) = box17503_14_gram1789_run16 := by decide +kernel

private def box17503_14_gram1789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a0))).map Grid.toRows)
private def box17503_14_gram1789_run24 : Option (Grid 11) := box17503_14_gram1789_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run24_eq : (box17503_14_gram1789_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a0)) = box17503_14_gram1789_run24 := by decide +kernel

private def box17503_14_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a85098))).map Grid.toRows)
private def box17503_14_gram1789_run32 : Option (Grid 11) := box17503_14_gram1789_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run32_eq : (box17503_14_gram1789_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a85098)) = box17503_14_gram1789_run32 := by decide +kernel

private def box17503_14_gram1789_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run32.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184))).map Grid.toRows)
private def box17503_14_gram1789_run40 : Option (Grid 11) := box17503_14_gram1789_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run40_eq : (box17503_14_gram1789_run32.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184)) = box17503_14_gram1789_run40 := by decide +kernel

private def box17503_14_gram1789_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1789_run40.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a0415021))).map Grid.toRows)
private def box17503_14_gram1789_run48 : Option (Grid 11) := box17503_14_gram1789_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1789_run48_eq : (box17503_14_gram1789_run40.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a941a0415021)) = box17503_14_gram1789_run48 := by decide +kernel

private theorem box17503_14_gram1789_run : box17503_14_gram1788_left.bind (run row17503Orientation.signs 56 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_14_gram1789_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_14_gram1789_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a8 box17503_14_gram1789_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a943904350439052 box17503_14_gram1789_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a0 box17503_14_gram1789_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a85098 box17503_14_gram1789_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184 box17503_14_gram1789_run40_eq (box17503_14_gram1789_run48_eq))))))

def box17503_14_gram1789 : Tree 11 := .close 56 0x80944093905292a150a1a941a041502121a0a280918082a94098a28592859184a94390524381a04182a0849093a8509840988295a2859285905292a1a25182a021a0918095a88295a94390435043905254a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram1789_checked : box17503_14_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1788_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1789_run (by decide +kernel)

private def box17503_14_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1788_right.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1790_run0 : Option (Grid 11) := box17503_14_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1790_run0_eq : (box17503_14_gram1788_right.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a851a850a89184a94384a140a1a381a081)) = box17503_14_gram1790_run0 := by decide +kernel

private def box17503_14_gram1790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1790_run0.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a8))).map Grid.toRows)
private def box17503_14_gram1790_run8 : Option (Grid 11) := box17503_14_gram1790_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1790_run8_eq : (box17503_14_gram1790_run0.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a8)) = box17503_14_gram1790_run8 := by decide +kernel

private def box17503_14_gram1790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1790_run8.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098))).map Grid.toRows)
private def box17503_14_gram1790_run16 : Option (Grid 11) := box17503_14_gram1790_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1790_run16_eq : (box17503_14_gram1790_run8.bind (run row17503Orientation.signs 8 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098)) = box17503_14_gram1790_run16 := by decide +kernel

private def box17503_14_gram1790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1790_run16.bind (run row17503Orientation.signs 6 0xa290a28082a9a2988295a285))).map Grid.toRows)
private def box17503_14_gram1790_run24 : Option (Grid 11) := box17503_14_gram1790_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1790_run24_eq : (box17503_14_gram1790_run16.bind (run row17503Orientation.signs 6 0xa290a28082a9a2988295a285)) = box17503_14_gram1790_run24 := by decide +kernel

private theorem box17503_14_gram1790_run : box17503_14_gram1788_right.bind (run row17503Orientation.signs 30 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a851a850a89184a94384a140a1a381a081) = box17503_14_gram1790_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a851a850a89184a94384a140a1a381a081 box17503_14_gram1790_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a8 box17503_14_gram1790_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098 box17503_14_gram1790_run16_eq (box17503_14_gram1790_run24_eq)))

def box17503_14_gram1790 : Tree 11 := .close 30 0xa290a28082a9a2988295a2859285a9849084a04182a0849095a84098a943905292a1a251215095a893a891a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram1790_checked : box17503_14_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1788_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1790_run (by decide +kernel)

def box17503_14_gram1788 : Tree 11 := .split 8 0x93a8a94393a8a943438191a484a1a381 8 10 (-58890198315323) box17503_14_gram1789 box17503_14_gram1790
private theorem box17503_14_gram1788_checked : box17503_14_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1784_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1788_run box17503_14_gram1788_left_eq box17503_14_gram1788_right_eq box17503_14_gram1789_checked box17503_14_gram1790_checked

def box17503_14_gram1784 : Tree 11 := .split 9 0x954354a1438153a851a884a1a38193818031 1 10 (132860030457040) box17503_14_gram1785 box17503_14_gram1788
private theorem box17503_14_gram1784_checked : box17503_14_gram1784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1783_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1784_run box17503_14_gram1784_left_eq box17503_14_gram1784_right_eq box17503_14_gram1785_checked box17503_14_gram1788_checked

private def box17503_14_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1783_right.bind (run row17503Orientation.signs 8 0x954354a193a853a851a850a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1791_run0 : Option (Grid 11) := box17503_14_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1791_run0_eq : (box17503_14_gram1783_right.bind (run row17503Orientation.signs 8 0x954354a193a853a851a850a1a3814381a08184318031)) = box17503_14_gram1791_run0 := by decide +kernel

private def box17503_14_gram1791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1791_run0.bind (run row17503Orientation.signs 3 0x954354a193a8))).map Grid.toRows)
private def box17503_14_gram1791_run8 : Option (Grid 11) := box17503_14_gram1791_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1791_run8_eq : (box17503_14_gram1791_run0.bind (run row17503Orientation.signs 3 0x954354a193a8)) = box17503_14_gram1791_run8 := by decide +kernel

private theorem box17503_14_gram1791_run : box17503_14_gram1783_right.bind (run row17503Orientation.signs 11 0x954354a193a853a851a850a1a3814381a08184318031) = box17503_14_gram1791_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a193a853a851a850a1a3814381a08184318031 box17503_14_gram1791_run0_eq (box17503_14_gram1791_run8_eq)

private def box17503_14_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1791_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1791_left : Option (Grid 11) := box17503_14_gram1791_leftRows.map Grid.ofRows
private theorem box17503_14_gram1791_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1791_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1791_left := by decide +kernel

private def box17503_14_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1791_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1791_right : Option (Grid 11) := box17503_14_gram1791_rightRows.map Grid.ofRows
private theorem box17503_14_gram1791_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1791_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1791_right := by decide +kernel

private def box17503_14_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1791_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081))).map Grid.toRows)
private def box17503_14_gram1792_run0 : Option (Grid 11) := box17503_14_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1792_run0_eq : (box17503_14_gram1791_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081)) = box17503_14_gram1792_run0 := by decide +kernel

private theorem box17503_14_gram1792_run : box17503_14_gram1791_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081) = box17503_14_gram1792_run0 :=
  box17503_14_gram1792_run0_eq

private def box17503_14_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1792_run0 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1792_left : Option (Grid 11) := box17503_14_gram1792_leftRows.map Grid.ofRows
private theorem box17503_14_gram1792_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1792_run0 0 0 8 10 (-58890198315323) false = box17503_14_gram1792_left := by decide +kernel

private def box17503_14_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1792_run0 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1792_right : Option (Grid 11) := box17503_14_gram1792_rightRows.map Grid.ofRows
private theorem box17503_14_gram1792_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1792_run0 0 0 8 10 (-58890198315323) true = box17503_14_gram1792_right := by decide +kernel

private def box17503_14_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1792_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25151a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1793_run0 : Option (Grid 11) := box17503_14_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1793_run0_eq : (box17503_14_gram1792_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25151a884a1a381a081)) = box17503_14_gram1793_run0 := by decide +kernel

private def box17503_14_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1793_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1793_run8 : Option (Grid 11) := box17503_14_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1793_run8_eq : (box17503_14_gram1793_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1793_run8 := by decide +kernel

private theorem box17503_14_gram1793_run : box17503_14_gram1792_left.bind (run row17503Orientation.signs 9 0xa25121a093a8a943a25151a884a1a381a081) = box17503_14_gram1793_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25121a093a8a943a25151a884a1a381a081 box17503_14_gram1793_run0_eq (box17503_14_gram1793_run8_eq)

private def box17503_14_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1793_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1793_left : Option (Grid 11) := box17503_14_gram1793_leftRows.map Grid.ofRows
private theorem box17503_14_gram1793_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1793_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1793_left := by decide +kernel

private def box17503_14_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1793_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1793_right : Option (Grid 11) := box17503_14_gram1793_rightRows.map Grid.ofRows
private theorem box17503_14_gram1793_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1793_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1793_right := by decide +kernel

private def box17503_14_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1793_left.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a94384a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1794_run0 : Option (Grid 11) := box17503_14_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1794_run0_eq : (box17503_14_gram1793_left.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a94384a140a1a3814381a081a251803121a0)) = box17503_14_gram1794_run0 := by decide +kernel

private def box17503_14_gram1794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1794_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a943))).map Grid.toRows)
private def box17503_14_gram1794_run8 : Option (Grid 11) := box17503_14_gram1794_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1794_run8_eq : (box17503_14_gram1794_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a943)) = box17503_14_gram1794_run8 := by decide +kernel

private def box17503_14_gram1794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1794_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a8))).map Grid.toRows)
private def box17503_14_gram1794_run16 : Option (Grid 11) := box17503_14_gram1794_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1794_run16_eq : (box17503_14_gram1794_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a14381a251425121a0321095a8)) = box17503_14_gram1794_run16 := by decide +kernel

private def box17503_14_gram1794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1794_run16.bind (run row17503Orientation.signs 5 0x20544293504350929052))).map Grid.toRows)
private def box17503_14_gram1794_run24 : Option (Grid 11) := box17503_14_gram1794_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1794_run24_eq : (box17503_14_gram1794_run16.bind (run row17503Orientation.signs 5 0x20544293504350929052)) = box17503_14_gram1794_run24 := by decide +kernel

private theorem box17503_14_gram1794_run : box17503_14_gram1793_left.bind (run row17503Orientation.signs 29 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a94384a140a1a3814381a081a251803121a0) = box17503_14_gram1794_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a94384a140a1a3814381a081a251803121a0 box17503_14_gram1794_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a943 box17503_14_gram1794_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2054429350435092905254a192a14381a251425121a0321095a8 box17503_14_gram1794_run16_eq (box17503_14_gram1794_run24_eq)))

def box17503_14_gram1794 : Tree 11 := .close 29 0x2054429350435092905254a192a14381a251425121a0321095a893a853a891a851a890a850a89184a94384a140a1a3814381a081a251803121a0
private theorem box17503_14_gram1794_checked : box17503_14_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1793_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1794_run (by decide +kernel)

private def box17503_14_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1793_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14381a251425121a093a853a891a851a8a94384a1a3814381a081a251803121a03210))).map Grid.toRows)
private def box17503_14_gram1795_run0 : Option (Grid 11) := box17503_14_gram1795_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1795_run0_eq : (box17503_14_gram1793_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14381a251425121a093a853a891a851a8a94384a1a3814381a081a251803121a03210)) = box17503_14_gram1795_run0 := by decide +kernel

private def box17503_14_gram1795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1795_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14381a251425121a093a853a891a851a8a943))).map Grid.toRows)
private def box17503_14_gram1795_run8 : Option (Grid 11) := box17503_14_gram1795_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1795_run8_eq : (box17503_14_gram1795_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14381a251425121a093a853a891a851a8a943)) = box17503_14_gram1795_run8 := by decide +kernel

private def box17503_14_gram1795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1795_run8.bind (run row17503Orientation.signs 7 0x321032542154429354a192a14381))).map Grid.toRows)
private def box17503_14_gram1795_run16 : Option (Grid 11) := box17503_14_gram1795_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1795_run16_eq : (box17503_14_gram1795_run8.bind (run row17503Orientation.signs 7 0x321032542154429354a192a14381)) = box17503_14_gram1795_run16 := by decide +kernel

private theorem box17503_14_gram1795_run : box17503_14_gram1793_right.bind (run row17503Orientation.signs 23 0x321032542154429354a192a14381a251425121a093a853a891a851a8a94384a1a3814381a081a251803121a03210) = box17503_14_gram1795_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032542154429354a192a14381a251425121a093a853a891a851a8a94384a1a3814381a081a251803121a03210 box17503_14_gram1795_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032542154429354a192a14381a251425121a093a853a891a851a8a943 box17503_14_gram1795_run8_eq (box17503_14_gram1795_run16_eq))

def box17503_14_gram1795 : Tree 11 := .close 23 0x321032542154429354a192a14381a251425121a093a853a891a851a8a94384a1a3814381a081a251803121a03210
private theorem box17503_14_gram1795_checked : box17503_14_gram1795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1793_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1795_run (by decide +kernel)

def box17503_14_gram1793 : Tree 11 := .split 9 0xa25121a093a8a943a25151a884a1a381a081 1 8 (194676495040075) box17503_14_gram1794 box17503_14_gram1795
private theorem box17503_14_gram1793_checked : box17503_14_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1792_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1793_run box17503_14_gram1793_left_eq box17503_14_gram1793_right_eq box17503_14_gram1794_checked box17503_14_gram1795_checked

private def box17503_14_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1792_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1796_run0 : Option (Grid 11) := box17503_14_gram1796_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run0_eq : (box17503_14_gram1792_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a891a851a850a8a94384a140a1a381a081)) = box17503_14_gram1796_run0 := by decide +kernel

private def box17503_14_gram1796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a8))).map Grid.toRows)
private def box17503_14_gram1796_run8 : Option (Grid 11) := box17503_14_gram1796_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run8_eq : (box17503_14_gram1796_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a8)) = box17503_14_gram1796_run8 := by decide +kernel

private def box17503_14_gram1796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a1))).map Grid.toRows)
private def box17503_14_gram1796_run16 : Option (Grid 11) := box17503_14_gram1796_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run16_eq : (box17503_14_gram1796_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a1)) = box17503_14_gram1796_run16 := by decide +kernel

private def box17503_14_gram1796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295))).map Grid.toRows)
private def box17503_14_gram1796_run24 : Option (Grid 11) := box17503_14_gram1796_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run24_eq : (box17503_14_gram1796_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295)) = box17503_14_gram1796_run24 := by decide +kernel

private def box17503_14_gram1796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run24.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285))).map Grid.toRows)
private def box17503_14_gram1796_run32 : Option (Grid 11) := box17503_14_gram1796_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run32_eq : (box17503_14_gram1796_run24.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285)) = box17503_14_gram1796_run32 := by decide +kernel

private def box17503_14_gram1796_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run32.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1))).map Grid.toRows)
private def box17503_14_gram1796_run40 : Option (Grid 11) := box17503_14_gram1796_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run40_eq : (box17503_14_gram1796_run32.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1)) = box17503_14_gram1796_run40 := by decide +kernel

private def box17503_14_gram1796_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run40.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251))).map Grid.toRows)
private def box17503_14_gram1796_run48 : Option (Grid 11) := box17503_14_gram1796_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run48_eq : (box17503_14_gram1796_run40.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251)) = box17503_14_gram1796_run48 := by decide +kernel

private def box17503_14_gram1796_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run48.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a0))).map Grid.toRows)
private def box17503_14_gram1796_run56 : Option (Grid 11) := box17503_14_gram1796_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run56_eq : (box17503_14_gram1796_run48.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a0)) = box17503_14_gram1796_run56 := by decide +kernel

private def box17503_14_gram1796_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run56.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a8))).map Grid.toRows)
private def box17503_14_gram1796_run64 : Option (Grid 11) := box17503_14_gram1796_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run64_eq : (box17503_14_gram1796_run56.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a8)) = box17503_14_gram1796_run64 := by decide +kernel

private def box17503_14_gram1796_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1796_run64.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a251))).map Grid.toRows)
private def box17503_14_gram1796_run72 : Option (Grid 11) := box17503_14_gram1796_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1796_run72_eq : (box17503_14_gram1796_run64.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a14381a251)) = box17503_14_gram1796_run72 := by decide +kernel

private theorem box17503_14_gram1796_run : box17503_14_gram1792_right.bind (run row17503Orientation.signs 80 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a891a851a850a8a94384a140a1a381a081) = box17503_14_gram1796_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a891a851a850a8a94384a140a1a381a081 box17503_14_gram1796_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a8 box17503_14_gram1796_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a1 box17503_14_gram1796_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295 box17503_14_gram1796_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285 box17503_14_gram1796_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1 box17503_14_gram1796_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251 box17503_14_gram1796_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a0 box17503_14_gram1796_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a8 box17503_14_gram1796_run64_eq (box17503_14_gram1796_run72_eq)))))))))

def box17503_14_gram1796 : Tree 11 := .close 80 0x4210409821a44293905292a14381a2514251a941502121a084909180321095a893a850a8905292a1a251a941a04121a091809130a31050a8409890439052a251a04121a050a84098a2859285905292a1a251a04182a021a095a840988295a285a943905292a1a25121a095a893a88295a943a25121a095a893a8a943924354a192a14381a2514251503121a093a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram1796_checked : box17503_14_gram1796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1792_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1796_run (by decide +kernel)

def box17503_14_gram1792 : Tree 11 := .split 7 0x4381a251215051a850a884a1a081 8 10 (-58890198315323) box17503_14_gram1793 box17503_14_gram1796
private theorem box17503_14_gram1792_checked : box17503_14_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1791_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1792_run box17503_14_gram1792_left_eq box17503_14_gram1792_right_eq box17503_14_gram1793_checked box17503_14_gram1796_checked

private def box17503_14_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1791_right.bind (run row17503Orientation.signs 8 0xa251215093a854a14381a941503153a891a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_14_gram1797_run0 : Option (Grid 11) := box17503_14_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1797_run0_eq : (box17503_14_gram1791_right.bind (run row17503Orientation.signs 8 0xa251215093a854a14381a941503153a891a851a891a451a484a1a381)) = box17503_14_gram1797_run0 := by decide +kernel

private def box17503_14_gram1797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1797_run0.bind (run row17503Orientation.signs 6 0xa251215093a854a14381a941))).map Grid.toRows)
private def box17503_14_gram1797_run8 : Option (Grid 11) := box17503_14_gram1797_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1797_run8_eq : (box17503_14_gram1797_run0.bind (run row17503Orientation.signs 6 0xa251215093a854a14381a941)) = box17503_14_gram1797_run8 := by decide +kernel

private theorem box17503_14_gram1797_run : box17503_14_gram1791_right.bind (run row17503Orientation.signs 14 0xa251215093a854a14381a941503153a891a851a891a451a484a1a381) = box17503_14_gram1797_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa251215093a854a14381a941503153a891a851a891a451a484a1a381 box17503_14_gram1797_run0_eq (box17503_14_gram1797_run8_eq)

private def box17503_14_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1797_run8 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1797_left : Option (Grid 11) := box17503_14_gram1797_leftRows.map Grid.ofRows
private theorem box17503_14_gram1797_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1797_run8 0 0 8 10 (-58890198315323) false = box17503_14_gram1797_left := by decide +kernel

private def box17503_14_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1797_run8 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1797_right : Option (Grid 11) := box17503_14_gram1797_rightRows.map Grid.ofRows
private theorem box17503_14_gram1797_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1797_run8 0 0 8 10 (-58890198315323) true = box17503_14_gram1797_right := by decide +kernel

private def box17503_14_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1797_left.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a143514251503195a893a853a851a8a943a381))).map Grid.toRows)
private def box17503_14_gram1798_run0 : Option (Grid 11) := box17503_14_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run0_eq : (box17503_14_gram1797_left.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a143514251503195a893a853a851a8a943a381)) = box17503_14_gram1798_run0 := by decide +kernel

private def box17503_14_gram1798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1798_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a14351))).map Grid.toRows)
private def box17503_14_gram1798_run8 : Option (Grid 11) := box17503_14_gram1798_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run8_eq : (box17503_14_gram1798_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a14351)) = box17503_14_gram1798_run8 := by decide +kernel

private def box17503_14_gram1798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1798_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a8))).map Grid.toRows)
private def box17503_14_gram1798_run16 : Option (Grid 11) := box17503_14_gram1798_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run16_eq : (box17503_14_gram1798_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a8)) = box17503_14_gram1798_run16 := by decide +kernel

private def box17503_14_gram1798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1798_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a8))).map Grid.toRows)
private def box17503_14_gram1798_run24 : Option (Grid 11) := box17503_14_gram1798_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run24_eq : (box17503_14_gram1798_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a8)) = box17503_14_gram1798_run24 := by decide +kernel

private def box17503_14_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1798_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a84296))).map Grid.toRows)
private def box17503_14_gram1798_run32 : Option (Grid 11) := box17503_14_gram1798_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run32_eq : (box17503_14_gram1798_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a84296)) = box17503_14_gram1798_run32 := by decide +kernel

private def box17503_14_gram1798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1798_run32.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_14_gram1798_run40 : Option (Grid 11) := box17503_14_gram1798_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1798_run40_eq : (box17503_14_gram1798_run32.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_14_gram1798_run40 := by decide +kernel

private theorem box17503_14_gram1798_run : box17503_14_gram1797_left.bind (run row17503Orientation.signs 42 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a143514251503195a893a853a851a8a943a381) = box17503_14_gram1798_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a143514251503195a893a853a851a8a943a381 box17503_14_gram1798_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a14351 box17503_14_gram1798_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a8 box17503_14_gram1798_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a8 box17503_14_gram1798_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032542154429392a12130321093a832a84296 box17503_14_gram1798_run32_eq (box17503_14_gram1798_run40_eq)))))

def box17503_14_gram1798 : Tree 11 := .close 42 0x321032542154429392a12130321093a832a8429682a58295a2852130321064a995a892a832a88295a285a9434351a251215095a893a882a58295a943924354a192a143514251503195a893a853a851a8a943a381
private theorem box17503_14_gram1798_checked : box17503_14_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1797_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1798_run (by decide +kernel)

private def box17503_14_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1797_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1799_run0 : Option (Grid 11) := box17503_14_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run0_eq : (box17503_14_gram1797_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a853a851a850a8a94384a140a1a381a081)) = box17503_14_gram1799_run0 := by decide +kernel

private def box17503_14_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a8))).map Grid.toRows)
private def box17503_14_gram1799_run8 : Option (Grid 11) := box17503_14_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run8_eq : (box17503_14_gram1799_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a8)) = box17503_14_gram1799_run8 := by decide +kernel

private def box17503_14_gram1799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a943))).map Grid.toRows)
private def box17503_14_gram1799_run16 : Option (Grid 11) := box17503_14_gram1799_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run16_eq : (box17503_14_gram1799_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a943)) = box17503_14_gram1799_run16 := by decide +kernel

private def box17503_14_gram1799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a9439043))).map Grid.toRows)
private def box17503_14_gram1799_run24 : Option (Grid 11) := box17503_14_gram1799_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run24_eq : (box17503_14_gram1799_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a9439043)) = box17503_14_gram1799_run24 := by decide +kernel

private def box17503_14_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a0))).map Grid.toRows)
private def box17503_14_gram1799_run32 : Option (Grid 11) := box17503_14_gram1799_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run32_eq : (box17503_14_gram1799_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a0)) = box17503_14_gram1799_run32 := by decide +kernel

private def box17503_14_gram1799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run32.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180))).map Grid.toRows)
private def box17503_14_gram1799_run40 : Option (Grid 11) := box17503_14_gram1799_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run40_eq : (box17503_14_gram1799_run32.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180)) = box17503_14_gram1799_run40 := by decide +kernel

private def box17503_14_gram1799_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run40.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a098))).map Grid.toRows)
private def box17503_14_gram1799_run48 : Option (Grid 11) := box17503_14_gram1799_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run48_eq : (box17503_14_gram1799_run40.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a098)) = box17503_14_gram1799_run48 := by decide +kernel

private def box17503_14_gram1799_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run48.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a582959052))).map Grid.toRows)
private def box17503_14_gram1799_run56 : Option (Grid 11) := box17503_14_gram1799_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run56_eq : (box17503_14_gram1799_run48.bind (run row17503Orientation.signs 8 0x321032542154429392a1438184902130321093a832a882a582959052)) = box17503_14_gram1799_run56 := by decide +kernel

private def box17503_14_gram1799_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1799_run56.bind (run row17503Orientation.signs 6 0x321032542154429392a14381))).map Grid.toRows)
private def box17503_14_gram1799_run64 : Option (Grid 11) := box17503_14_gram1799_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1799_run64_eq : (box17503_14_gram1799_run56.bind (run row17503Orientation.signs 6 0x321032542154429392a14381)) = box17503_14_gram1799_run64 := by decide +kernel

private theorem box17503_14_gram1799_run : box17503_14_gram1797_right.bind (run row17503Orientation.signs 70 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a853a851a850a8a94384a140a1a381a081) = box17503_14_gram1799_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a853a851a850a8a94384a140a1a381a081 box17503_14_gram1799_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a8 box17503_14_gram1799_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a943 box17503_14_gram1799_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a9439043 box17503_14_gram1799_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a0 box17503_14_gram1799_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180 box17503_14_gram1799_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a098 box17503_14_gram1799_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429392a1438184902130321093a832a882a582959052 box17503_14_gram1799_run56_eq (box17503_14_gram1799_run64_eq))))))))

def box17503_14_gram1799 : Tree 11 := .close 70 0x321032542154429392a1438184902130321093a832a882a58295905292a1a2514251a94121a0918095a8a0985098a285905292a1a251a94121a09180913050988295a28590439052a25121a095a893a850988295a2859285a94390439052435195a893a892a882a58295a94354a192a14351a251503121a095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram1799_checked : box17503_14_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1797_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1799_run (by decide +kernel)

def box17503_14_gram1797 : Tree 11 := .split 14 0xa251215093a854a14381a941503153a891a851a891a451a484a1a381 8 10 (-58890198315323) box17503_14_gram1798 box17503_14_gram1799
private theorem box17503_14_gram1797_checked : box17503_14_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1791_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1797_run box17503_14_gram1797_left_eq box17503_14_gram1797_right_eq box17503_14_gram1798_checked box17503_14_gram1799_checked

def box17503_14_gram1791 : Tree 11 := .split 11 0x954354a193a853a851a850a1a3814381a08184318031 1 10 (132860030457040) box17503_14_gram1792 box17503_14_gram1797
private theorem box17503_14_gram1791_checked : box17503_14_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1783_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1791_run box17503_14_gram1791_left_eq box17503_14_gram1791_right_eq box17503_14_gram1792_checked box17503_14_gram1797_checked

def box17503_14_gram1783 : Tree 11 := .split 2 0xa9419031 1 8 (188687280159868) box17503_14_gram1784 box17503_14_gram1791
theorem box17503_14_gram1783_checked : box17503_14_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1765_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1783_run box17503_14_gram1783_left_eq box17503_14_gram1783_right_eq box17503_14_gram1784_checked box17503_14_gram1791_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

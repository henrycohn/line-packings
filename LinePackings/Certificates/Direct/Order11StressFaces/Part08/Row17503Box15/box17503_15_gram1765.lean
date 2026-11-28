module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1739_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_15_gram1765_run0 : Option (Grid 11) := box17503_15_gram1765_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1765_run0_eq : (box17503_15_gram1739_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_15_gram1765_run0 := by decide +kernel

private theorem box17503_15_gram1765_run : box17503_15_gram1739_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_15_gram1765_run0 :=
  box17503_15_gram1765_run0_eq

private def box17503_15_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1765_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1765_left : Option (Grid 11) := box17503_15_gram1765_leftRows.map Grid.ofRows
private theorem box17503_15_gram1765_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1765_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1765_left := by decide +kernel

private def box17503_15_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1765_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1765_right : Option (Grid 11) := box17503_15_gram1765_rightRows.map Grid.ofRows
private theorem box17503_15_gram1765_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1765_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1765_right := by decide +kernel

private def box17503_15_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1765_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_15_gram1766_run0 : Option (Grid 11) := box17503_15_gram1766_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1766_run0_eq : (box17503_15_gram1765_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_15_gram1766_run0 := by decide +kernel

private theorem box17503_15_gram1766_run : box17503_15_gram1765_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_15_gram1766_run0 :=
  box17503_15_gram1766_run0_eq

private def box17503_15_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1766_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1766_left : Option (Grid 11) := box17503_15_gram1766_leftRows.map Grid.ofRows
private theorem box17503_15_gram1766_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1766_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1766_left := by decide +kernel

private def box17503_15_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1766_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1766_right : Option (Grid 11) := box17503_15_gram1766_rightRows.map Grid.ofRows
private theorem box17503_15_gram1766_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1766_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1766_right := by decide +kernel

private def box17503_15_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1766_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a193814381a25153a851a884a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1767_run0 : Option (Grid 11) := box17503_15_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1767_run0_eq : (box17503_15_gram1766_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a193814381a25153a851a884a1a381a081a941)) = box17503_15_gram1767_run0 := by decide +kernel

private def box17503_15_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1767_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a19381))).map Grid.toRows)
private def box17503_15_gram1767_run8 : Option (Grid 11) := box17503_15_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1767_run8_eq : (box17503_15_gram1767_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a19381)) = box17503_15_gram1767_run8 := by decide +kernel

private def box17503_15_gram1767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1767_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a093a8))).map Grid.toRows)
private def box17503_15_gram1767_run16 : Option (Grid 11) := box17503_15_gram1767_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1767_run16_eq : (box17503_15_gram1767_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a093a8)) = box17503_15_gram1767_run16 := by decide +kernel

private theorem box17503_15_gram1767_run : box17503_15_gram1766_left.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a193814381a25153a851a884a1a381a081a941) = box17503_15_gram1767_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a193814381a25153a851a884a1a381a081a941 box17503_15_gram1767_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a19381 box17503_15_gram1767_run8_eq (box17503_15_gram1767_run16_eq))

private def box17503_15_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1767_run16 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1767_left : Option (Grid 11) := box17503_15_gram1767_leftRows.map Grid.ofRows
private theorem box17503_15_gram1767_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1767_run16 0 0 8 10 (-59891209889708) false = box17503_15_gram1767_left := by decide +kernel

private def box17503_15_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1767_run16 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1767_right : Option (Grid 11) := box17503_15_gram1767_rightRows.map Grid.ofRows
private theorem box17503_15_gram1767_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1767_run16 0 0 8 10 (-59891209889708) true = box17503_15_gram1767_right := by decide +kernel

private def box17503_15_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1767_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a28591849084a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1768_run0 : Option (Grid 11) := box17503_15_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1768_run0_eq : (box17503_15_gram1767_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a28591849084a94384a140a1a381a08182a0)) = box17503_15_gram1768_run0 := by decide +kernel

private def box17503_15_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1768_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram1768_run8 : Option (Grid 11) := box17503_15_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1768_run8_eq : (box17503_15_gram1768_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a285)) = box17503_15_gram1768_run8 := by decide +kernel

private def box17503_15_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1768_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a143817251))).map Grid.toRows)
private def box17503_15_gram1768_run16 : Option (Grid 11) := box17503_15_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1768_run16_eq : (box17503_15_gram1768_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a143817251)) = box17503_15_gram1768_run16 := by decide +kernel

private def box17503_15_gram1768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1768_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a84098))).map Grid.toRows)
private def box17503_15_gram1768_run24 : Option (Grid 11) := box17503_15_gram1768_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1768_run24_eq : (box17503_15_gram1768_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041913093a84098)) = box17503_15_gram1768_run24 := by decide +kernel

private def box17503_15_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1768_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram1768_run32 : Option (Grid 11) := box17503_15_gram1768_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1768_run32_eq : (box17503_15_gram1768_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram1768_run32 := by decide +kernel

private theorem box17503_15_gram1768_run : box17503_15_gram1767_left.bind (run row17503Orientation.signs 33 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a28591849084a94384a140a1a381a08182a0) = box17503_15_gram1768_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a28591849084a94384a140a1a381a08182a0 box17503_15_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a285 box17503_15_gram1768_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a143817251 box17503_15_gram1768_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a941a041913093a84098 box17503_15_gram1768_run24_eq (box17503_15_gram1768_run32_eq))))

def box17503_15_gram1768 : Tree 11 := .close 33 0x905292a190a150a1a941a041913093a840989276a285a943905297a192a14381725182a021a095a893a891a851a850a8a28591849084a94384a140a1a381a08182a0
private theorem box17503_15_gram1768_checked : box17503_15_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1767_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1768_run (by decide +kernel)

private def box17503_15_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1767_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a850a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1769_run0 : Option (Grid 11) := box17503_15_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1769_run0_eq : (box17503_15_gram1767_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a850a8a2859184a94384a1a381a08182a0)) = box17503_15_gram1769_run0 := by decide +kernel

private def box17503_15_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1769_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a8))).map Grid.toRows)
private def box17503_15_gram1769_run8 : Option (Grid 11) := box17503_15_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1769_run8_eq : (box17503_15_gram1769_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a8)) = box17503_15_gram1769_run8 := by decide +kernel

private def box17503_15_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1769_run8.bind (run row17503Orientation.signs 7 0x905290a150a1a041409892769285))).map Grid.toRows)
private def box17503_15_gram1769_run16 : Option (Grid 11) := box17503_15_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1769_run16_eq : (box17503_15_gram1769_run8.bind (run row17503Orientation.signs 7 0x905290a150a1a041409892769285)) = box17503_15_gram1769_run16 := by decide +kernel

private theorem box17503_15_gram1769_run : box17503_15_gram1767_right.bind (run row17503Orientation.signs 23 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a850a8a2859184a94384a1a381a08182a0) = box17503_15_gram1769_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a850a8a2859184a94384a1a381a08182a0 box17503_15_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a8 box17503_15_gram1769_run8_eq (box17503_15_gram1769_run16_eq))

def box17503_15_gram1769 : Tree 11 := .close 23 0x905290a150a1a041409892769285905297a192a1725182a021a095a851a850a8a2859184a94384a1a381a08182a0
private theorem box17503_15_gram1769_checked : box17503_15_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1767_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1769_run (by decide +kernel)

def box17503_15_gram1767 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a093a8a285a943954382a093a875a154a193814381a25153a851a884a1a381a081a941 8 10 (-59891209889708) box17503_15_gram1768 box17503_15_gram1769
private theorem box17503_15_gram1767_checked : box17503_15_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1766_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1767_run box17503_15_gram1767_left_eq box17503_15_gram1767_right_eq box17503_15_gram1768_checked box17503_15_gram1769_checked

private def box17503_15_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1766_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a25193a853a851a8938484a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1770_run0 : Option (Grid 11) := box17503_15_gram1770_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1770_run0_eq : (box17503_15_gram1766_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a25193a853a851a8938484a1a381a081a941)) = box17503_15_gram1770_run0 := by decide +kernel

private def box17503_15_gram1770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a251))).map Grid.toRows)
private def box17503_15_gram1770_run8 : Option (Grid 11) := box17503_15_gram1770_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1770_run8_eq : (box17503_15_gram1770_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a251)) = box17503_15_gram1770_run8 := by decide +kernel

private def box17503_15_gram1770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1770_run16 : Option (Grid 11) := box17503_15_gram1770_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1770_run16_eq : (box17503_15_gram1770_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a251)) = box17503_15_gram1770_run16 := by decide +kernel

private def box17503_15_gram1770_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_15_gram1770_run24 : Option (Grid 11) := box17503_15_gram1770_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1770_run24_eq : (box17503_15_gram1770_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285)) = box17503_15_gram1770_run24 := by decide +kernel

private def box17503_15_gram1770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_run24.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1770_run32 : Option (Grid 11) := box17503_15_gram1770_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1770_run32_eq : (box17503_15_gram1770_run24.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1770_run32 := by decide +kernel

private theorem box17503_15_gram1770_run : box17503_15_gram1766_right.bind (run row17503Orientation.signs 38 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a25193a853a851a8938484a1a381a081a941) = box17503_15_gram1770_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a25193a853a851a8938484a1a381a081a941 box17503_15_gram1770_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a251 box17503_15_gram1770_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a251 box17503_15_gram1770_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285 box17503_15_gram1770_run24_eq (box17503_15_gram1770_run32_eq))))

private def box17503_15_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1770_run32 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1770_left : Option (Grid 11) := box17503_15_gram1770_leftRows.map Grid.ofRows
private theorem box17503_15_gram1770_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1770_run32 0 0 8 10 (-59891209889708) false = box17503_15_gram1770_left := by decide +kernel

private def box17503_15_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1770_run32 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1770_right : Option (Grid 11) := box17503_15_gram1770_rightRows.map Grid.ofRows
private theorem box17503_15_gram1770_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1770_run32 0 0 8 10 (-59891209889708) true = box17503_15_gram1770_right := by decide +kernel

private def box17503_15_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184908487a3a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1771_run0 : Option (Grid 11) := box17503_15_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run0_eq : (box17503_15_gram1770_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184908487a3a94384a140a1a381a08182a0)) = box17503_15_gram1771_run0 := by decide +kernel

private def box17503_15_gram1771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1771_run8 : Option (Grid 11) := box17503_15_gram1771_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run8_eq : (box17503_15_gram1771_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184)) = box17503_15_gram1771_run8 := by decide +kernel

private def box17503_15_gram1771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a0))).map Grid.toRows)
private def box17503_15_gram1771_run16 : Option (Grid 11) := box17503_15_gram1771_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run16_eq : (box17503_15_gram1771_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a0)) = box17503_15_gram1771_run16 := by decide +kernel

private def box17503_15_gram1771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043))).map Grid.toRows)
private def box17503_15_gram1771_run24 : Option (Grid 11) := box17503_15_gram1771_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run24_eq : (box17503_15_gram1771_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043)) = box17503_15_gram1771_run24 := by decide +kernel

private def box17503_15_gram1771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a041))).map Grid.toRows)
private def box17503_15_gram1771_run32 : Option (Grid 11) := box17503_15_gram1771_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run32_eq : (box17503_15_gram1771_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a041)) = box17503_15_gram1771_run32 := by decide +kernel

private def box17503_15_gram1771_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a091409130))).map Grid.toRows)
private def box17503_15_gram1771_run40 : Option (Grid 11) := box17503_15_gram1771_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run40_eq : (box17503_15_gram1771_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a091409130)) = box17503_15_gram1771_run40 := by decide +kernel

private def box17503_15_gram1771_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1771_run40.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_15_gram1771_run48 : Option (Grid 11) := box17503_15_gram1771_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1771_run48_eq : (box17503_15_gram1771_run40.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_15_gram1771_run48 := by decide +kernel

private theorem box17503_15_gram1771_run : box17503_15_gram1770_left.bind (run row17503Orientation.signs 50 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184908487a3a94384a140a1a381a08182a0) = box17503_15_gram1771_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184908487a3a94384a140a1a381a08182a0 box17503_15_gram1771_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184 box17503_15_gram1771_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a0 box17503_15_gram1771_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043 box17503_15_gram1771_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a041 box17503_15_gram1771_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a190a150a1a251a941a04121a091409130 box17503_15_gram1771_run40_eq (box17503_15_gram1771_run48_eq))))))

def box17503_15_gram1771 : Tree 11 := .close 50 0x905292a190a150a1a251a941a04121a09140913040989276905292a190a140a17251a04121a0913097a893a84098a285a9435043905275a154a192a14381a25182a021a095a893a853a891a851a850a8a2859184908487a3a94384a140a1a381a08182a0
private theorem box17503_15_gram1771_checked : box17503_15_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1770_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1771_run (by decide +kernel)

private def box17503_15_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1770_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1772_run0 : Option (Grid 11) := box17503_15_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1772_run0_eq : (box17503_15_gram1770_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0)) = box17503_15_gram1772_run0 := by decide +kernel

private def box17503_15_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1772_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1772_run8 : Option (Grid 11) := box17503_15_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1772_run8_eq : (box17503_15_gram1772_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a2859184)) = box17503_15_gram1772_run8 := by decide +kernel

private def box17503_15_gram1772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1772_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a8))).map Grid.toRows)
private def box17503_15_gram1772_run16 : Option (Grid 11) := box17503_15_gram1772_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1772_run16_eq : (box17503_15_gram1772_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a8)) = box17503_15_gram1772_run16 := by decide +kernel

private def box17503_15_gram1772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1772_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a285))).map Grid.toRows)
private def box17503_15_gram1772_run24 : Option (Grid 11) := box17503_15_gram1772_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1772_run24_eq : (box17503_15_gram1772_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913040989276a285)) = box17503_15_gram1772_run24 := by decide +kernel

private def box17503_15_gram1772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1772_run24.bind (run row17503Orientation.signs 5 0x905292a190a150a1a941))).map Grid.toRows)
private def box17503_15_gram1772_run32 : Option (Grid 11) := box17503_15_gram1772_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1772_run32_eq : (box17503_15_gram1772_run24.bind (run row17503Orientation.signs 5 0x905292a190a150a1a941)) = box17503_15_gram1772_run32 := by decide +kernel

private theorem box17503_15_gram1772_run : box17503_15_gram1770_right.bind (run row17503Orientation.signs 37 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0) = box17503_15_gram1772_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0 box17503_15_gram1772_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a2859184 box17503_15_gram1772_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a8 box17503_15_gram1772_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a190a150a1a941a04121a0a9809180913040989276a285 box17503_15_gram1772_run24_eq (box17503_15_gram1772_run32_eq))))

def box17503_15_gram1772 : Tree 11 := .close 37 0x905292a190a150a1a941a04121a0a9809180913040989276a2859043905292a1a251725182a021a097a895a875a893a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0
private theorem box17503_15_gram1772_checked : box17503_15_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1770_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1772_run (by decide +kernel)

def box17503_15_gram1770 : Tree 11 := .split 38 0xa28582a0a28582a0a28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a28582a0a25121a0a25121a0a25121a0a943954354a14381a25193a853a851a8938484a1a381a081a941 8 10 (-59891209889708) box17503_15_gram1771 box17503_15_gram1772
private theorem box17503_15_gram1770_checked : box17503_15_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1766_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1770_run box17503_15_gram1770_left_eq box17503_15_gram1770_right_eq box17503_15_gram1771_checked box17503_15_gram1772_checked

def box17503_15_gram1766 : Tree 11 := .split 2 0x43818031 1 10 (121284412105608) box17503_15_gram1767 box17503_15_gram1770
private theorem box17503_15_gram1766_checked : box17503_15_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1765_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1766_run box17503_15_gram1766_left_eq box17503_15_gram1766_right_eq box17503_15_gram1767_checked box17503_15_gram1770_checked

private def box17503_15_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1765_right.bind (run row17503Orientation.signs 8 0x9381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram1773_run0 : Option (Grid 11) := box17503_15_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1773_run0_eq : (box17503_15_gram1765_right.bind (run row17503Orientation.signs 8 0x9381438153a891a851a884a1a3818031)) = box17503_15_gram1773_run0 := by decide +kernel

private theorem box17503_15_gram1773_run : box17503_15_gram1765_right.bind (run row17503Orientation.signs 8 0x9381438153a891a851a884a1a3818031) = box17503_15_gram1773_run0 :=
  box17503_15_gram1773_run0_eq

private def box17503_15_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1773_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1773_left : Option (Grid 11) := box17503_15_gram1773_leftRows.map Grid.ofRows
private theorem box17503_15_gram1773_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1773_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1773_left := by decide +kernel

private def box17503_15_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1773_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1773_right : Option (Grid 11) := box17503_15_gram1773_rightRows.map Grid.ofRows
private theorem box17503_15_gram1773_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1773_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1773_right := by decide +kernel

private def box17503_15_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1773_left.bind (run row17503Orientation.signs 8 0x93a8a943438193a8954384a154a1a381a941))).map Grid.toRows)
private def box17503_15_gram1774_run0 : Option (Grid 11) := box17503_15_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1774_run0_eq : (box17503_15_gram1773_left.bind (run row17503Orientation.signs 8 0x93a8a943438193a8954384a154a1a381a941)) = box17503_15_gram1774_run0 := by decide +kernel

private def box17503_15_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1774_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_15_gram1774_run8 : Option (Grid 11) := box17503_15_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1774_run8_eq : (box17503_15_gram1774_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_15_gram1774_run8 := by decide +kernel

private theorem box17503_15_gram1774_run : box17503_15_gram1773_left.bind (run row17503Orientation.signs 9 0x93a8a943438193a8954384a154a1a381a941) = box17503_15_gram1774_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a943438193a8954384a154a1a381a941 box17503_15_gram1774_run0_eq (box17503_15_gram1774_run8_eq)

private def box17503_15_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1774_run8 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1774_left : Option (Grid 11) := box17503_15_gram1774_leftRows.map Grid.ofRows
private theorem box17503_15_gram1774_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1774_run8 0 0 8 10 (-59891209889708) false = box17503_15_gram1774_left := by decide +kernel

private def box17503_15_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1774_run8 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1774_right : Option (Grid 11) := box17503_15_gram1774_rightRows.map Grid.ofRows
private theorem box17503_15_gram1774_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1774_run8 0 0 8 10 (-59891209889708) true = box17503_15_gram1774_right := by decide +kernel

private def box17503_15_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1774_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a853a891a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram1775_run0 : Option (Grid 11) := box17503_15_gram1775_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1775_run0_eq : (box17503_15_gram1774_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a853a891a851a850a8918484a1a381a081)) = box17503_15_gram1775_run0 := by decide +kernel

private def box17503_15_gram1775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1775_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a8))).map Grid.toRows)
private def box17503_15_gram1775_run8 : Option (Grid 11) := box17503_15_gram1775_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1775_run8_eq : (box17503_15_gram1775_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a8)) = box17503_15_gram1775_run8 := by decide +kernel

private def box17503_15_gram1775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1775_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a8))).map Grid.toRows)
private def box17503_15_gram1775_run16 : Option (Grid 11) := box17503_15_gram1775_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1775_run16_eq : (box17503_15_gram1775_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a94395a8)) = box17503_15_gram1775_run16 := by decide +kernel

private def box17503_15_gram1775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1775_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_15_gram1775_run24 : Option (Grid 11) := box17503_15_gram1775_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1775_run24_eq : (box17503_15_gram1775_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_15_gram1775_run24 := by decide +kernel

private theorem box17503_15_gram1775_run : box17503_15_gram1774_left.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a853a891a851a850a8918484a1a381a081) = box17503_15_gram1775_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a853a891a851a850a8918484a1a381a081 box17503_15_gram1775_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a8 box17503_15_gram1775_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a093a8a94395a8 box17503_15_gram1775_run16_eq (box17503_15_gram1775_run24_eq)))

private def box17503_15_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1775_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1775_left : Option (Grid 11) := box17503_15_gram1775_leftRows.map Grid.ofRows
private theorem box17503_15_gram1775_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1775_run24 0 0 1 8 (195128340053689) false = box17503_15_gram1775_left := by decide +kernel

private def box17503_15_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1775_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1775_right : Option (Grid 11) := box17503_15_gram1775_rightRows.map Grid.ofRows
private theorem box17503_15_gram1775_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1775_run24 0 0 1 8 (195128340053689) true = box17503_15_gram1775_right := by decide +kernel

private def box17503_15_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1775_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a38143817251))).map Grid.toRows)
private def box17503_15_gram1776_run0 : Option (Grid 11) := box17503_15_gram1776_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1776_run0_eq : (box17503_15_gram1775_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a38143817251)) = box17503_15_gram1776_run0 := by decide +kernel

private def box17503_15_gram1776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1776_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_15_gram1776_run8 : Option (Grid 11) := box17503_15_gram1776_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1776_run8_eq : (box17503_15_gram1776_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_15_gram1776_run8 := by decide +kernel

private theorem box17503_15_gram1776_run : box17503_15_gram1775_left.bind (run row17503Orientation.signs 12 0x312032a921a993a89276918497a3a94384a1a38143817251) = box17503_15_gram1776_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a89276918497a3a94384a1a38143817251 box17503_15_gram1776_run0_eq (box17503_15_gram1776_run8_eq)

def box17503_15_gram1776 : Tree 11 := .close 12 0x312032a921a993a89276918497a3a94384a1a38143817251
private theorem box17503_15_gram1776_checked : box17503_15_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1775_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1776_run (by decide +kernel)

private def box17503_15_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1775_right.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a192a1a3814381a081a2517251803121a0))).map Grid.toRows)
private def box17503_15_gram1777_run0 : Option (Grid 11) := box17503_15_gram1777_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1777_run0_eq : (box17503_15_gram1775_right.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a192a1a3814381a081a2517251803121a0)) = box17503_15_gram1777_run0 := by decide +kernel

private def box17503_15_gram1777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1777_run0.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a1))).map Grid.toRows)
private def box17503_15_gram1777_run8 : Option (Grid 11) := box17503_15_gram1777_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1777_run8_eq : (box17503_15_gram1777_run0.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a1)) = box17503_15_gram1777_run8 := by decide +kernel

private def box17503_15_gram1777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1777_run8.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram1777_run16 : Option (Grid 11) := box17503_15_gram1777_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1777_run16_eq : (box17503_15_gram1777_run8.bind (run row17503Orientation.signs 8 0x90535092905292a1a251502121a0918095a893a853a851a8)) = box17503_15_gram1777_run16 := by decide +kernel

private def box17503_15_gram1777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1777_run16.bind (run row17503Orientation.signs 4 0x90535092905292a1))).map Grid.toRows)
private def box17503_15_gram1777_run24 : Option (Grid 11) := box17503_15_gram1777_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1777_run24_eq : (box17503_15_gram1777_run16.bind (run row17503Orientation.signs 4 0x90535092905292a1)) = box17503_15_gram1777_run24 := by decide +kernel

private theorem box17503_15_gram1777_run : box17503_15_gram1775_right.bind (run row17503Orientation.signs 28 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a192a1a3814381a081a2517251803121a0) = box17503_15_gram1777_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a192a1a3814381a081a2517251803121a0 box17503_15_gram1777_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a1 box17503_15_gram1777_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90535092905292a1a251502121a0918095a893a853a851a8 box17503_15_gram1777_run16_eq (box17503_15_gram1777_run24_eq)))

def box17503_15_gram1777 : Tree 11 := .close 28 0x90535092905292a1a251502121a0918095a893a853a851a890a850a89276918497a3a943905284a192a1a3814381a081a2517251803121a0
private theorem box17503_15_gram1777_checked : box17503_15_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1775_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1777_run (by decide +kernel)

def box17503_15_gram1775 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a25121a093a8a94395a893a8a94375a14381a2515031215093a853a891a851a850a8918484a1a381a081 1 8 (195128340053689) box17503_15_gram1776 box17503_15_gram1777
private theorem box17503_15_gram1775_checked : box17503_15_gram1775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1774_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1775_run box17503_15_gram1775_left_eq box17503_15_gram1775_right_eq box17503_15_gram1776_checked box17503_15_gram1777_checked

private def box17503_15_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1774_right.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a850a8918487a3a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1778_run0 : Option (Grid 11) := box17503_15_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run0_eq : (box17503_15_gram1774_right.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a850a8918487a3a94384a140a1a381a081)) = box17503_15_gram1778_run0 := by decide +kernel

private def box17503_15_gram1778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run0.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram1778_run8 : Option (Grid 11) := box17503_15_gram1778_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run8_eq : (box17503_15_gram1778_run0.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a8)) = box17503_15_gram1778_run8 := by decide +kernel

private def box17503_15_gram1778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run8.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a1))).map Grid.toRows)
private def box17503_15_gram1778_run16 : Option (Grid 11) := box17503_15_gram1778_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run16_eq : (box17503_15_gram1778_run8.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a1)) = box17503_15_gram1778_run16 := by decide +kernel

private def box17503_15_gram1778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run16.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a9439052))).map Grid.toRows)
private def box17503_15_gram1778_run24 : Option (Grid 11) := box17503_15_gram1778_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run24_eq : (box17503_15_gram1778_run16.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a9439052)) = box17503_15_gram1778_run24 := by decide +kernel

private def box17503_15_gram1778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run24.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251))).map Grid.toRows)
private def box17503_15_gram1778_run32 : Option (Grid 11) := box17503_15_gram1778_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run32_eq : (box17503_15_gram1778_run24.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251)) = box17503_15_gram1778_run32 := by decide +kernel

private def box17503_15_gram1778_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run32.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251))).map Grid.toRows)
private def box17503_15_gram1778_run40 : Option (Grid 11) := box17503_15_gram1778_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run40_eq : (box17503_15_gram1778_run32.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251)) = box17503_15_gram1778_run40 := by decide +kernel

private def box17503_15_gram1778_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run40.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a8))).map Grid.toRows)
private def box17503_15_gram1778_run48 : Option (Grid 11) := box17503_15_gram1778_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run48_eq : (box17503_15_gram1778_run40.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a8)) = box17503_15_gram1778_run48 := by decide +kernel

private def box17503_15_gram1778_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run48.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381))).map Grid.toRows)
private def box17503_15_gram1778_run56 : Option (Grid 11) := box17503_15_gram1778_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run56_eq : (box17503_15_gram1778_run48.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381)) = box17503_15_gram1778_run56 := by decide +kernel

private def box17503_15_gram1778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run56.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a04191402140))).map Grid.toRows)
private def box17503_15_gram1778_run64 : Option (Grid 11) := box17503_15_gram1778_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run64_eq : (box17503_15_gram1778_run56.bind (run row17503Orientation.signs 8 0x904292a142a190a1a251a941a04191402140)) = box17503_15_gram1778_run64 := by decide +kernel

private def box17503_15_gram1778_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1778_run64.bind (run row17503Orientation.signs 1 0x9042))).map Grid.toRows)
private def box17503_15_gram1778_run72 : Option (Grid 11) := box17503_15_gram1778_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1778_run72_eq : (box17503_15_gram1778_run64.bind (run row17503Orientation.signs 1 0x9042)) = box17503_15_gram1778_run72 := by decide +kernel

private theorem box17503_15_gram1778_run : box17503_15_gram1774_right.bind (run row17503Orientation.signs 73 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a850a8918487a3a94384a140a1a381a081) = box17503_15_gram1778_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a850a8918487a3a94384a140a1a381a081 box17503_15_gram1778_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a8 box17503_15_gram1778_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a1 box17503_15_gram1778_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a9439052 box17503_15_gram1778_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251 box17503_15_gram1778_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251 box17503_15_gram1778_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a8 box17503_15_gram1778_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381 box17503_15_gram1778_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x904292a142a190a1a251a941a04191402140 box17503_15_gram1778_run64_eq (box17503_15_gram1778_run72_eq)))))))))

def box17503_15_gram1778 : Tree 11 := .close 73 0x904292a142a190a1a251a941a041914021404098927691844293905292a142a14381a2517251425121a084909130321093a850a891849084a943905292a14381a251a04121a0849050a84098905292a1a251a04121a097a895a893a84098a943905292a1a25121a095a893a8a94387a175a14381a2515031215093a853a891a851a850a8918487a3a94384a140a1a381a081
private theorem box17503_15_gram1778_checked : box17503_15_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1774_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1778_run (by decide +kernel)

def box17503_15_gram1774 : Tree 11 := .split 9 0x93a8a943438193a8954384a154a1a381a941 8 10 (-59891209889708) box17503_15_gram1775 box17503_15_gram1778
private theorem box17503_15_gram1774_checked : box17503_15_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1773_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1774_run box17503_15_gram1774_left_eq box17503_15_gram1774_right_eq box17503_15_gram1775_checked box17503_15_gram1778_checked

private def box17503_15_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1773_right.bind (run row17503Orientation.signs 3 0x954354a1a941))).map Grid.toRows)
private def box17503_15_gram1779_run0 : Option (Grid 11) := box17503_15_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1779_run0_eq : (box17503_15_gram1773_right.bind (run row17503Orientation.signs 3 0x954354a1a941)) = box17503_15_gram1779_run0 := by decide +kernel

private theorem box17503_15_gram1779_run : box17503_15_gram1773_right.bind (run row17503Orientation.signs 3 0x954354a1a941) = box17503_15_gram1779_run0 :=
  box17503_15_gram1779_run0_eq

private def box17503_15_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1779_run0 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1779_left : Option (Grid 11) := box17503_15_gram1779_leftRows.map Grid.ofRows
private theorem box17503_15_gram1779_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1779_run0 0 0 8 10 (-59891209889708) false = box17503_15_gram1779_left := by decide +kernel

private def box17503_15_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1779_run0 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1779_right : Option (Grid 11) := box17503_15_gram1779_rightRows.map Grid.ofRows
private theorem box17503_15_gram1779_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1779_run0 0 0 8 10 (-59891209889708) true = box17503_15_gram1779_right := by decide +kernel

private def box17503_15_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1779_left.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031215053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1780_run0 : Option (Grid 11) := box17503_15_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1780_run0_eq : (box17503_15_gram1779_left.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031215053a891a851a850a884a1a381a081)) = box17503_15_gram1780_run0 := by decide +kernel

private def box17503_15_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1780_run0.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031))).map Grid.toRows)
private def box17503_15_gram1780_run8 : Option (Grid 11) := box17503_15_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1780_run8_eq : (box17503_15_gram1780_run0.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031)) = box17503_15_gram1780_run8 := by decide +kernel

private def box17503_15_gram1780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1780_run8.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a0))).map Grid.toRows)
private def box17503_15_gram1780_run16 : Option (Grid 11) := box17503_15_gram1780_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1780_run16_eq : (box17503_15_gram1780_run8.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a0)) = box17503_15_gram1780_run16 := by decide +kernel

private def box17503_15_gram1780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1780_run16.bind (run row17503Orientation.signs 2 0x9243a251))).map Grid.toRows)
private def box17503_15_gram1780_run24 : Option (Grid 11) := box17503_15_gram1780_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1780_run24_eq : (box17503_15_gram1780_run16.bind (run row17503Orientation.signs 2 0x9243a251)) = box17503_15_gram1780_run24 := by decide +kernel

private theorem box17503_15_gram1780_run : box17503_15_gram1779_left.bind (run row17503Orientation.signs 26 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031215053a891a851a850a884a1a381a081) = box17503_15_gram1780_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031215053a891a851a850a884a1a381a081 box17503_15_gram1780_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031 box17503_15_gram1780_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9243a251425121a0321095a893a8a943a25121a0 box17503_15_gram1780_run16_eq (box17503_15_gram1780_run24_eq)))

private def box17503_15_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1780_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1780_left : Option (Grid 11) := box17503_15_gram1780_leftRows.map Grid.ofRows
private theorem box17503_15_gram1780_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1780_run24 0 0 1 8 (195128340053689) false = box17503_15_gram1780_left := by decide +kernel

private def box17503_15_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1780_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1780_right : Option (Grid 11) := box17503_15_gram1780_rightRows.map Grid.ofRows
private theorem box17503_15_gram1780_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1780_run24 0 0 1 8 (195128340053689) true = box17503_15_gram1780_right := by decide +kernel

private def box17503_15_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1780_left.bind (run row17503Orientation.signs 8 0x1053509292a1a25121a0918053a851a890a850a89184a943905284a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1781_run0 : Option (Grid 11) := box17503_15_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1781_run0_eq : (box17503_15_gram1780_left.bind (run row17503Orientation.signs 8 0x1053509292a1a25121a0918053a851a890a850a89184a943905284a1a3814381a081a251803121a0)) = box17503_15_gram1781_run0 := by decide +kernel

private def box17503_15_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1781_run0.bind (run row17503Orientation.signs 8 0x1053509292a1a25121a0918053a851a890a850a89184a943))).map Grid.toRows)
private def box17503_15_gram1781_run8 : Option (Grid 11) := box17503_15_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1781_run8_eq : (box17503_15_gram1781_run0.bind (run row17503Orientation.signs 8 0x1053509292a1a25121a0918053a851a890a850a89184a943)) = box17503_15_gram1781_run8 := by decide +kernel

private def box17503_15_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1781_run8.bind (run row17503Orientation.signs 4 0x1053509292a1a251))).map Grid.toRows)
private def box17503_15_gram1781_run16 : Option (Grid 11) := box17503_15_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1781_run16_eq : (box17503_15_gram1781_run8.bind (run row17503Orientation.signs 4 0x1053509292a1a251)) = box17503_15_gram1781_run16 := by decide +kernel

private theorem box17503_15_gram1781_run : box17503_15_gram1780_left.bind (run row17503Orientation.signs 20 0x1053509292a1a25121a0918053a851a890a850a89184a943905284a1a3814381a081a251803121a0) = box17503_15_gram1781_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x1053509292a1a25121a0918053a851a890a850a89184a943905284a1a3814381a081a251803121a0 box17503_15_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x1053509292a1a25121a0918053a851a890a850a89184a943 box17503_15_gram1781_run8_eq (box17503_15_gram1781_run16_eq))

def box17503_15_gram1781 : Tree 11 := .close 20 0x1053509292a1a25121a0918053a851a890a850a89184a943905284a1a3814381a081a251803121a0
private theorem box17503_15_gram1781_checked : box17503_15_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1780_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1781_run (by decide +kernel)

private def box17503_15_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1780_right.bind (run row17503Orientation.signs 8 0x4098905292a1502121a095a891a851a850a8a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1782_run0 : Option (Grid 11) := box17503_15_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1782_run0_eq : (box17503_15_gram1780_right.bind (run row17503Orientation.signs 8 0x4098905292a1502121a095a891a851a850a8a94384a140a1a3814381a0818031)) = box17503_15_gram1782_run0 := by decide +kernel

private def box17503_15_gram1782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1782_run0.bind (run row17503Orientation.signs 8 0x4098905292a1502121a095a891a851a8))).map Grid.toRows)
private def box17503_15_gram1782_run8 : Option (Grid 11) := box17503_15_gram1782_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1782_run8_eq : (box17503_15_gram1782_run0.bind (run row17503Orientation.signs 8 0x4098905292a1502121a095a891a851a8)) = box17503_15_gram1782_run8 := by decide +kernel

private theorem box17503_15_gram1782_run : box17503_15_gram1780_right.bind (run row17503Orientation.signs 16 0x4098905292a1502121a095a891a851a850a8a94384a140a1a3814381a0818031) = box17503_15_gram1782_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4098905292a1502121a095a891a851a850a8a94384a140a1a3814381a0818031 box17503_15_gram1782_run0_eq (box17503_15_gram1782_run8_eq)

def box17503_15_gram1782 : Tree 11 := .close 16 0x4098905292a1502121a095a891a851a850a8a94384a140a1a3814381a0818031
private theorem box17503_15_gram1782_checked : box17503_15_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1780_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1782_run (by decide +kernel)

def box17503_15_gram1780 : Tree 11 := .split 26 0x9243a251425121a0321095a893a8a943a25121a093a8a25121a054a14381a251a9415031215053a891a851a850a884a1a381a081 1 8 (195128340053689) box17503_15_gram1781 box17503_15_gram1782
private theorem box17503_15_gram1780_checked : box17503_15_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1779_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1780_run box17503_15_gram1780_left_eq box17503_15_gram1780_right_eq box17503_15_gram1781_checked box17503_15_gram1782_checked

private def box17503_15_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1779_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a853a891a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1783_run0 : Option (Grid 11) := box17503_15_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run0_eq : (box17503_15_gram1779_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a853a891a851a850a884a140a1a381a081)) = box17503_15_gram1783_run0 := by decide +kernel

private def box17503_15_gram1783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a8))).map Grid.toRows)
private def box17503_15_gram1783_run8 : Option (Grid 11) := box17503_15_gram1783_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run8_eq : (box17503_15_gram1783_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a8)) = box17503_15_gram1783_run8 := by decide +kernel

private def box17503_15_gram1783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a251))).map Grid.toRows)
private def box17503_15_gram1783_run16 : Option (Grid 11) := box17503_15_gram1783_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run16_eq : (box17503_15_gram1783_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a251)) = box17503_15_gram1783_run16 := by decide +kernel

private def box17503_15_gram1783_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285))).map Grid.toRows)
private def box17503_15_gram1783_run24 : Option (Grid 11) := box17503_15_gram1783_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run24_eq : (box17503_15_gram1783_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285)) = box17503_15_gram1783_run24 := by decide +kernel

private def box17503_15_gram1783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a041))).map Grid.toRows)
private def box17503_15_gram1783_run32 : Option (Grid 11) := box17503_15_gram1783_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run32_eq : (box17503_15_gram1783_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a041)) = box17503_15_gram1783_run32 := by decide +kernel

private def box17503_15_gram1783_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a8))).map Grid.toRows)
private def box17503_15_gram1783_run40 : Option (Grid 11) := box17503_15_gram1783_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run40_eq : (box17503_15_gram1783_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a8)) = box17503_15_gram1783_run40 := by decide +kernel

private def box17503_15_gram1783_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run40.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a94390439052))).map Grid.toRows)
private def box17503_15_gram1783_run48 : Option (Grid 11) := box17503_15_gram1783_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run48_eq : (box17503_15_gram1783_run40.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a94390439052)) = box17503_15_gram1783_run48 := by decide +kernel

private def box17503_15_gram1783_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run48.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a084909130))).map Grid.toRows)
private def box17503_15_gram1783_run56 : Option (Grid 11) := box17503_15_gram1783_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run56_eq : (box17503_15_gram1783_run48.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a084909130)) = box17503_15_gram1783_run56 := by decide +kernel

private def box17503_15_gram1783_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run56.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a840989184))).map Grid.toRows)
private def box17503_15_gram1783_run64 : Option (Grid 11) := box17503_15_gram1783_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run64_eq : (box17503_15_gram1783_run56.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a941502121a0918050a840989184)) = box17503_15_gram1783_run64 := by decide +kernel

private def box17503_15_gram1783_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1783_run64.bind (run row17503Orientation.signs 4 0x40988094905292a1))).map Grid.toRows)
private def box17503_15_gram1783_run72 : Option (Grid 11) := box17503_15_gram1783_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1783_run72_eq : (box17503_15_gram1783_run64.bind (run row17503Orientation.signs 4 0x40988094905292a1)) = box17503_15_gram1783_run72 := by decide +kernel

private theorem box17503_15_gram1783_run : box17503_15_gram1779_right.bind (run row17503Orientation.signs 76 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a853a891a851a850a884a140a1a381a081) = box17503_15_gram1783_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a853a891a851a850a884a140a1a381a081 box17503_15_gram1783_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a8 box17503_15_gram1783_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a251 box17503_15_gram1783_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285 box17503_15_gram1783_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a041 box17503_15_gram1783_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a8 box17503_15_gram1783_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a94390439052 box17503_15_gram1783_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a084909130 box17503_15_gram1783_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905292a1a251a941502121a0918050a840989184 box17503_15_gram1783_run64_eq (box17503_15_gram1783_run72_eq)))))))))

def box17503_15_gram1783 : Tree 11 := .close 76 0x40988094905292a1a251a941502121a0918050a8409891849084905292a1a251a04121a08490913095a893a850a840989184a9439043905292a14381a251a04121a08490a31095a850a840989184a94390524381a251a04121a0849040989285905282a095a89285a943a25182a021a095a893a8a943a25121a093a8a9434381a2515031215093a853a891a851a850a884a140a1a381a081
private theorem box17503_15_gram1783_checked : box17503_15_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1779_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1783_run (by decide +kernel)

def box17503_15_gram1779 : Tree 11 := .split 3 0x954354a1a941 8 10 (-59891209889708) box17503_15_gram1780 box17503_15_gram1783
private theorem box17503_15_gram1779_checked : box17503_15_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1773_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1779_run box17503_15_gram1779_left_eq box17503_15_gram1779_right_eq box17503_15_gram1780_checked box17503_15_gram1783_checked

def box17503_15_gram1773 : Tree 11 := .split 8 0x9381438153a891a851a884a1a3818031 1 10 (121284412105608) box17503_15_gram1774 box17503_15_gram1779
private theorem box17503_15_gram1773_checked : box17503_15_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1765_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1773_run box17503_15_gram1773_left_eq box17503_15_gram1773_right_eq box17503_15_gram1774_checked box17503_15_gram1779_checked

def box17503_15_gram1765 : Tree 11 := .split 3 0x9031938191a8 1 8 (189161105121101) box17503_15_gram1766 box17503_15_gram1773
theorem box17503_15_gram1765_checked : box17503_15_gram1765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1739_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1765_run box17503_15_gram1765_left_eq box17503_15_gram1765_right_eq box17503_15_gram1766_checked box17503_15_gram1773_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

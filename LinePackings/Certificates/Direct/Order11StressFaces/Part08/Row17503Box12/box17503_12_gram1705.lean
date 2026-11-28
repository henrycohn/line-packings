module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1704_left.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram1705_run0 : Option (Grid 11) := box17503_12_gram1705_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1705_run0_eq : (box17503_12_gram1704_left.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram1705_run0 := by decide +kernel

private theorem box17503_12_gram1705_run : box17503_12_gram1704_left.bind (run row17503Orientation.signs 1 0x9183) = box17503_12_gram1705_run0 :=
  box17503_12_gram1705_run0_eq

private def box17503_12_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1705_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1705_left : Option (Grid 11) := box17503_12_gram1705_leftRows.map Grid.ofRows
private theorem box17503_12_gram1705_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1705_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1705_left := by decide +kernel

private def box17503_12_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1705_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1705_right : Option (Grid 11) := box17503_12_gram1705_rightRows.map Grid.ofRows
private theorem box17503_12_gram1705_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1705_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1705_right := by decide +kernel

private def box17503_12_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1705_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_12_gram1706_run0 : Option (Grid 11) := box17503_12_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1706_run0_eq : (box17503_12_gram1705_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_12_gram1706_run0 := by decide +kernel

private theorem box17503_12_gram1706_run : box17503_12_gram1705_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_12_gram1706_run0 :=
  box17503_12_gram1706_run0_eq

private def box17503_12_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1706_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1706_left : Option (Grid 11) := box17503_12_gram1706_leftRows.map Grid.ofRows
private theorem box17503_12_gram1706_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1706_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1706_left := by decide +kernel

private def box17503_12_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1706_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1706_right : Option (Grid 11) := box17503_12_gram1706_rightRows.map Grid.ofRows
private theorem box17503_12_gram1706_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1706_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1706_right := by decide +kernel

private def box17503_12_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1706_left.bind (run row17503Orientation.signs 8 0x93a84381a251a94151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1707_run0 : Option (Grid 11) := box17503_12_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1707_run0_eq : (box17503_12_gram1706_left.bind (run row17503Orientation.signs 8 0x93a84381a251a94151a89184918384a1a38193818031)) = box17503_12_gram1707_run0 := by decide +kernel

private def box17503_12_gram1707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1707_run0.bind (run row17503Orientation.signs 3 0x93a84381a251))).map Grid.toRows)
private def box17503_12_gram1707_run8 : Option (Grid 11) := box17503_12_gram1707_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1707_run8_eq : (box17503_12_gram1707_run0.bind (run row17503Orientation.signs 3 0x93a84381a251)) = box17503_12_gram1707_run8 := by decide +kernel

private theorem box17503_12_gram1707_run : box17503_12_gram1706_left.bind (run row17503Orientation.signs 11 0x93a84381a251a94151a89184918384a1a38193818031) = box17503_12_gram1707_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a84381a251a94151a89184918384a1a38193818031 box17503_12_gram1707_run0_eq (box17503_12_gram1707_run8_eq)

private def box17503_12_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1707_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1707_left : Option (Grid 11) := box17503_12_gram1707_leftRows.map Grid.ofRows
private theorem box17503_12_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1707_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1707_left := by decide +kernel

private def box17503_12_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1707_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1707_right : Option (Grid 11) := box17503_12_gram1707_rightRows.map Grid.ofRows
private theorem box17503_12_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1707_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1707_right := by decide +kernel

private def box17503_12_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1707_left.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a850a89184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1708_run0 : Option (Grid 11) := box17503_12_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1708_run0_eq : (box17503_12_gram1707_left.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a850a89184a94384a154a140a1a381a081)) = box17503_12_gram1708_run0 := by decide +kernel

private def box17503_12_gram1708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1708_run0.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1708_run8 : Option (Grid 11) := box17503_12_gram1708_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1708_run8_eq : (box17503_12_gram1708_run0.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a8)) = box17503_12_gram1708_run8 := by decide +kernel

private def box17503_12_gram1708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1708_run8.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8))).map Grid.toRows)
private def box17503_12_gram1708_run16 : Option (Grid 11) := box17503_12_gram1708_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1708_run16_eq : (box17503_12_gram1708_run8.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8)) = box17503_12_gram1708_run16 := by decide +kernel

private def box17503_12_gram1708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1708_run16.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0))).map Grid.toRows)
private def box17503_12_gram1708_run24 : Option (Grid 11) := box17503_12_gram1708_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1708_run24_eq : (box17503_12_gram1708_run16.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a9409130409892859043905282a0)) = box17503_12_gram1708_run24 := by decide +kernel

private def box17503_12_gram1708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1708_run24.bind (run row17503Orientation.signs 4 0x1053509290a150a1))).map Grid.toRows)
private def box17503_12_gram1708_run32 : Option (Grid 11) := box17503_12_gram1708_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1708_run32_eq : (box17503_12_gram1708_run24.bind (run row17503Orientation.signs 4 0x1053509290a150a1)) = box17503_12_gram1708_run32 := by decide +kernel

private theorem box17503_12_gram1708_run : box17503_12_gram1707_left.bind (run row17503Orientation.signs 36 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a850a89184a94384a154a140a1a381a081) = box17503_12_gram1708_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a850a89184a94384a154a140a1a381a081 box17503_12_gram1708_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a8 box17503_12_gram1708_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8 box17503_12_gram1708_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x1053509290a150a1a041a9409130409892859043905282a0 box17503_12_gram1708_run24_eq (box17503_12_gram1708_run32_eq))))

def box17503_12_gram1708 : Tree 11 := .close 36 0x1053509290a150a1a041a9409130409892859043905282a0a285928582a095a8a285a94382a093a8a94395434381a251215093a853a851a850a89184a94384a154a140a1a381a081
private theorem box17503_12_gram1708_checked : box17503_12_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1707_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1708_run (by decide +kernel)

private def box17503_12_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1707_right.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1709_run0 : Option (Grid 11) := box17503_12_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1709_run0_eq : (box17503_12_gram1707_right.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a381a081)) = box17503_12_gram1709_run0 := by decide +kernel

private def box17503_12_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1709_run0.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a8))).map Grid.toRows)
private def box17503_12_gram1709_run8 : Option (Grid 11) := box17503_12_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1709_run8_eq : (box17503_12_gram1709_run0.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a8)) = box17503_12_gram1709_run8 := by decide +kernel

private def box17503_12_gram1709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1709_run8.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285))).map Grid.toRows)
private def box17503_12_gram1709_run16 : Option (Grid 11) := box17503_12_gram1709_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1709_run16_eq : (box17503_12_gram1709_run8.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285)) = box17503_12_gram1709_run16 := by decide +kernel

private def box17503_12_gram1709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1709_run16.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a285))).map Grid.toRows)
private def box17503_12_gram1709_run24 : Option (Grid 11) := box17503_12_gram1709_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1709_run24_eq : (box17503_12_gram1709_run16.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a285)) = box17503_12_gram1709_run24 := by decide +kernel

private def box17503_12_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1709_run24.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a84098))).map Grid.toRows)
private def box17503_12_gram1709_run32 : Option (Grid 11) := box17503_12_gram1709_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1709_run32_eq : (box17503_12_gram1709_run24.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a84098)) = box17503_12_gram1709_run32 := by decide +kernel

private theorem box17503_12_gram1709_run : box17503_12_gram1707_right.bind (run row17503Orientation.signs 40 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a381a081) = box17503_12_gram1709_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a381a081 box17503_12_gram1709_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a8 box17503_12_gram1709_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285 box17503_12_gram1709_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a285 box17503_12_gram1709_run24_eq (box17503_12_gram1709_run32_eq))))

def box17503_12_gram1709 : Tree 11 := .close 40 0xa8418490905250a140a1a04195a840989285a9439052438182a0849095a8a2859285a9439043905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a381a081
private theorem box17503_12_gram1709_checked : box17503_12_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1707_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1709_run (by decide +kernel)

def box17503_12_gram1707 : Tree 11 := .split 11 0x93a84381a251a94151a89184918384a1a38193818031 1 10 (131456694272336) box17503_12_gram1708 box17503_12_gram1709
private theorem box17503_12_gram1707_checked : box17503_12_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1706_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1707_run box17503_12_gram1707_left_eq box17503_12_gram1707_right_eq box17503_12_gram1708_checked box17503_12_gram1709_checked

private def box17503_12_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1706_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_12_gram1710_run0 : Option (Grid 11) := box17503_12_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1710_run0_eq : (box17503_12_gram1706_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031)) = box17503_12_gram1710_run0 := by decide +kernel

private def box17503_12_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1710_run0.bind (run row17503Orientation.signs 3 0x954393a854a1))).map Grid.toRows)
private def box17503_12_gram1710_run8 : Option (Grid 11) := box17503_12_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1710_run8_eq : (box17503_12_gram1710_run0.bind (run row17503Orientation.signs 3 0x954393a854a1)) = box17503_12_gram1710_run8 := by decide +kernel

private theorem box17503_12_gram1710_run : box17503_12_gram1706_right.bind (run row17503Orientation.signs 11 0x954393a854a14381a94153a891a851a884a1a3818031) = box17503_12_gram1710_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954393a854a14381a94153a891a851a884a1a3818031 box17503_12_gram1710_run0_eq (box17503_12_gram1710_run8_eq)

private def box17503_12_gram1710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1710_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1710_left : Option (Grid 11) := box17503_12_gram1710_leftRows.map Grid.ofRows
private theorem box17503_12_gram1710_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1710_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1710_left := by decide +kernel

private def box17503_12_gram1710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1710_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1710_right : Option (Grid 11) := box17503_12_gram1710_rightRows.map Grid.ofRows
private theorem box17503_12_gram1710_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1710_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1710_right := by decide +kernel

private def box17503_12_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1710_left.bind (run row17503Orientation.signs 5 0x93a84381a94384a1a381))).map Grid.toRows)
private def box17503_12_gram1711_run0 : Option (Grid 11) := box17503_12_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1711_run0_eq : (box17503_12_gram1710_left.bind (run row17503Orientation.signs 5 0x93a84381a94384a1a381)) = box17503_12_gram1711_run0 := by decide +kernel

private theorem box17503_12_gram1711_run : box17503_12_gram1710_left.bind (run row17503Orientation.signs 5 0x93a84381a94384a1a381) = box17503_12_gram1711_run0 :=
  box17503_12_gram1711_run0_eq

private def box17503_12_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1711_run0 0 0 8 10 (-44466694524760) false).map Grid.toRows)
private def box17503_12_gram1711_left : Option (Grid 11) := box17503_12_gram1711_leftRows.map Grid.ofRows
private theorem box17503_12_gram1711_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1711_run0 0 0 8 10 (-44466694524760) false = box17503_12_gram1711_left := by decide +kernel

private def box17503_12_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1711_run0 0 0 8 10 (-44466694524760) true).map Grid.toRows)
private def box17503_12_gram1711_right : Option (Grid 11) := box17503_12_gram1711_rightRows.map Grid.ofRows
private theorem box17503_12_gram1711_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1711_run0 0 0 8 10 (-44466694524760) true = box17503_12_gram1711_right := by decide +kernel

private def box17503_12_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1711_left.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1712_run0 : Option (Grid 11) := box17503_12_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1712_run0_eq : (box17503_12_gram1711_left.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_12_gram1712_run0 := by decide +kernel

private def box17503_12_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1712_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1712_run8 : Option (Grid 11) := box17503_12_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1712_run8_eq : (box17503_12_gram1712_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a8)) = box17503_12_gram1712_run8 := by decide +kernel

private def box17503_12_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1712_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a1))).map Grid.toRows)
private def box17503_12_gram1712_run16 : Option (Grid 11) := box17503_12_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1712_run16_eq : (box17503_12_gram1712_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a1)) = box17503_12_gram1712_run16 := by decide +kernel

private def box17503_12_gram1712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1712_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180))).map Grid.toRows)
private def box17503_12_gram1712_run24 : Option (Grid 11) := box17503_12_gram1712_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1712_run24_eq : (box17503_12_gram1712_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490a9809180)) = box17503_12_gram1712_run24 := by decide +kernel

private def box17503_12_gram1712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1712_run24.bind (run row17503Orientation.signs 3 0x8094905292a1))).map Grid.toRows)
private def box17503_12_gram1712_run32 : Option (Grid 11) := box17503_12_gram1712_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1712_run32_eq : (box17503_12_gram1712_run24.bind (run row17503Orientation.signs 3 0x8094905292a1)) = box17503_12_gram1712_run32 := by decide +kernel

private theorem box17503_12_gram1712_run : box17503_12_gram1711_left.bind (run row17503Orientation.signs 35 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_12_gram1712_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081 box17503_12_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a8 box17503_12_gram1712_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a1 box17503_12_gram1712_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a150a1a251a941a04121a08490a9809180 box17503_12_gram1712_run24_eq (box17503_12_gram1712_run32_eq))))

def box17503_12_gram1712 : Tree 11 := .close 35 0x8094905292a150a1a251a941a04121a08490a9809180913095a84098a94390435043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_12_gram1712_checked : box17503_12_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1711_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1712_run (by decide +kernel)

private def box17503_12_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1711_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1713_run0 : Option (Grid 11) := box17503_12_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1713_run0_eq : (box17503_12_gram1711_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a851a850a89184a94384a140a1a381a081)) = box17503_12_gram1713_run0 := by decide +kernel

private def box17503_12_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1713_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a8))).map Grid.toRows)
private def box17503_12_gram1713_run8 : Option (Grid 11) := box17503_12_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1713_run8_eq : (box17503_12_gram1713_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a8)) = box17503_12_gram1713_run8 := by decide +kernel

private theorem box17503_12_gram1713_run : box17503_12_gram1711_right.bind (run row17503Orientation.signs 16 0x843043104098905292a1a251215095a851a850a89184a94384a140a1a381a081) = box17503_12_gram1713_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x843043104098905292a1a251215095a851a850a89184a94384a140a1a381a081 box17503_12_gram1713_run0_eq (box17503_12_gram1713_run8_eq)

def box17503_12_gram1713 : Tree 11 := .close 16 0x843043104098905292a1a251215095a851a850a89184a94384a140a1a381a081
private theorem box17503_12_gram1713_checked : box17503_12_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1711_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1713_run (by decide +kernel)

def box17503_12_gram1711 : Tree 11 := .split 5 0x93a84381a94384a1a381 8 10 (-44466694524760) box17503_12_gram1712 box17503_12_gram1713
private theorem box17503_12_gram1711_checked : box17503_12_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1710_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1711_run box17503_12_gram1711_left_eq box17503_12_gram1711_right_eq box17503_12_gram1712_checked box17503_12_gram1713_checked

private def box17503_12_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1710_right.bind (run row17503Orientation.signs 6 0x93a8a943438191a484a1a381))).map Grid.toRows)
private def box17503_12_gram1714_run0 : Option (Grid 11) := box17503_12_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1714_run0_eq : (box17503_12_gram1710_right.bind (run row17503Orientation.signs 6 0x93a8a943438191a484a1a381)) = box17503_12_gram1714_run0 := by decide +kernel

private theorem box17503_12_gram1714_run : box17503_12_gram1710_right.bind (run row17503Orientation.signs 6 0x93a8a943438191a484a1a381) = box17503_12_gram1714_run0 :=
  box17503_12_gram1714_run0_eq

private def box17503_12_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1714_run0 0 0 8 10 (-44466694524760) false).map Grid.toRows)
private def box17503_12_gram1714_left : Option (Grid 11) := box17503_12_gram1714_leftRows.map Grid.ofRows
private theorem box17503_12_gram1714_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1714_run0 0 0 8 10 (-44466694524760) false = box17503_12_gram1714_left := by decide +kernel

private def box17503_12_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1714_run0 0 0 8 10 (-44466694524760) true).map Grid.toRows)
private def box17503_12_gram1714_right : Option (Grid 11) := box17503_12_gram1714_rightRows.map Grid.ofRows
private theorem box17503_12_gram1714_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1714_run0 0 0 8 10 (-44466694524760) true = box17503_12_gram1714_right := by decide +kernel

private def box17503_12_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1714_left.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1715_run0 : Option (Grid 11) := box17503_12_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run0_eq : (box17503_12_gram1714_left.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_12_gram1715_run0 := by decide +kernel

private def box17503_12_gram1715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1715_run0.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1715_run8 : Option (Grid 11) := box17503_12_gram1715_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run8_eq : (box17503_12_gram1715_run0.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a8)) = box17503_12_gram1715_run8 := by decide +kernel

private def box17503_12_gram1715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1715_run8.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a9439052))).map Grid.toRows)
private def box17503_12_gram1715_run16 : Option (Grid 11) := box17503_12_gram1715_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run16_eq : (box17503_12_gram1715_run8.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a9439052)) = box17503_12_gram1715_run16 := by decide +kernel

private def box17503_12_gram1715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1715_run16.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a0))).map Grid.toRows)
private def box17503_12_gram1715_run24 : Option (Grid 11) := box17503_12_gram1715_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run24_eq : (box17503_12_gram1715_run16.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a0)) = box17503_12_gram1715_run24 := by decide +kernel

private def box17503_12_gram1715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1715_run24.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a984))).map Grid.toRows)
private def box17503_12_gram1715_run32 : Option (Grid 11) := box17503_12_gram1715_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run32_eq : (box17503_12_gram1715_run24.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a984)) = box17503_12_gram1715_run32 := by decide +kernel

private def box17503_12_gram1715_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1715_run32.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140))).map Grid.toRows)
private def box17503_12_gram1715_run40 : Option (Grid 11) := box17503_12_gram1715_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1715_run40_eq : (box17503_12_gram1715_run32.bind (run row17503Orientation.signs 8 0xa932a251a94121a03290a28032409140)) = box17503_12_gram1715_run40 := by decide +kernel

private theorem box17503_12_gram1715_run : box17503_12_gram1714_left.bind (run row17503Orientation.signs 48 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_12_gram1715_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_12_gram1715_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a8 box17503_12_gram1715_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a9439052 box17503_12_gram1715_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a0 box17503_12_gram1715_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a984 box17503_12_gram1715_run32_eq (box17503_12_gram1715_run40_eq)))))

def box17503_12_gram1715 : Tree 11 := .close 48 0xa932a251a94121a03290a28032409140a31093a8429840988295a2859285a98491849084905292a150a1a251a04182a021a0849095a8a09840988295a943905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_12_gram1715_checked : box17503_12_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1714_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1715_run (by decide +kernel)

private def box17503_12_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1714_right.bind (run row17503Orientation.signs 8 0x8490905292a1a2515031215095a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1716_run0 : Option (Grid 11) := box17503_12_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1716_run0_eq : (box17503_12_gram1714_right.bind (run row17503Orientation.signs 8 0x8490905292a1a2515031215095a853a851a850a8a94384a140a1a381a081)) = box17503_12_gram1716_run0 := by decide +kernel

private def box17503_12_gram1716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1716_run0.bind (run row17503Orientation.signs 7 0x8490905292a1a2515031215095a8))).map Grid.toRows)
private def box17503_12_gram1716_run8 : Option (Grid 11) := box17503_12_gram1716_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1716_run8_eq : (box17503_12_gram1716_run0.bind (run row17503Orientation.signs 7 0x8490905292a1a2515031215095a8)) = box17503_12_gram1716_run8 := by decide +kernel

private theorem box17503_12_gram1716_run : box17503_12_gram1714_right.bind (run row17503Orientation.signs 15 0x8490905292a1a2515031215095a853a851a850a8a94384a140a1a381a081) = box17503_12_gram1716_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8490905292a1a2515031215095a853a851a850a8a94384a140a1a381a081 box17503_12_gram1716_run0_eq (box17503_12_gram1716_run8_eq)

def box17503_12_gram1716 : Tree 11 := .close 15 0x8490905292a1a2515031215095a853a851a850a8a94384a140a1a381a081
private theorem box17503_12_gram1716_checked : box17503_12_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1714_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1716_run (by decide +kernel)

def box17503_12_gram1714 : Tree 11 := .split 6 0x93a8a943438191a484a1a381 8 10 (-44466694524760) box17503_12_gram1715 box17503_12_gram1716
private theorem box17503_12_gram1714_checked : box17503_12_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1710_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1714_run box17503_12_gram1714_left_eq box17503_12_gram1714_right_eq box17503_12_gram1715_checked box17503_12_gram1716_checked

def box17503_12_gram1710 : Tree 11 := .split 11 0x954393a854a14381a94153a891a851a884a1a3818031 1 10 (131456694272336) box17503_12_gram1711 box17503_12_gram1714
private theorem box17503_12_gram1710_checked : box17503_12_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1706_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1710_run box17503_12_gram1710_left_eq box17503_12_gram1710_right_eq box17503_12_gram1711_checked box17503_12_gram1714_checked

def box17503_12_gram1706 : Tree 11 := .split 3 0x9031938191a8 1 8 (187740317091245) box17503_12_gram1707 box17503_12_gram1710
private theorem box17503_12_gram1706_checked : box17503_12_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1705_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1706_run box17503_12_gram1706_left_eq box17503_12_gram1706_right_eq box17503_12_gram1707_checked box17503_12_gram1710_checked

private theorem box17503_12_gram1717_run : box17503_12_gram1705_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1705_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1705_right

private def box17503_12_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1705_right 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1717_left : Option (Grid 11) := box17503_12_gram1717_leftRows.map Grid.ofRows
private theorem box17503_12_gram1717_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1705_right 0 0 1 8 (187740317091245) false = box17503_12_gram1717_left := by decide +kernel

private def box17503_12_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1705_right 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1717_right : Option (Grid 11) := box17503_12_gram1717_rightRows.map Grid.ofRows
private theorem box17503_12_gram1717_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1705_right 0 0 1 8 (187740317091245) true = box17503_12_gram1717_right := by decide +kernel

private def box17503_12_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1717_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839031918487a384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1718_run0 : Option (Grid 11) := box17503_12_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1718_run0_eq : (box17503_12_gram1717_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839031918487a384a1a38193818031)) = box17503_12_gram1718_run0 := by decide +kernel

private def box17503_12_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1718_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941))).map Grid.toRows)
private def box17503_12_gram1718_run8 : Option (Grid 11) := box17503_12_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1718_run8_eq : (box17503_12_gram1718_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941)) = box17503_12_gram1718_run8 := by decide +kernel

private theorem box17503_12_gram1718_run : box17503_12_gram1717_left.bind (run row17503Orientation.signs 13 0x93a8a941918393a8a94191839031918487a384a1a38193818031) = box17503_12_gram1718_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a8a94191839031918487a384a1a38193818031 box17503_12_gram1718_run0_eq (box17503_12_gram1718_run8_eq)

private def box17503_12_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1718_run8 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1718_left : Option (Grid 11) := box17503_12_gram1718_leftRows.map Grid.ofRows
private theorem box17503_12_gram1718_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1718_run8 0 0 8 10 (-32039551703678) false = box17503_12_gram1718_left := by decide +kernel

private def box17503_12_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1718_run8 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1718_right : Option (Grid 11) := box17503_12_gram1718_rightRows.map Grid.ofRows
private theorem box17503_12_gram1718_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1718_run8 0 0 8 10 (-32039551703678) true = box17503_12_gram1718_right := by decide +kernel

private def box17503_12_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1718_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a853a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1719_run0 : Option (Grid 11) := box17503_12_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1719_run0_eq : (box17503_12_gram1718_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a853a851a850a89184918384a1a381a081)) = box17503_12_gram1719_run0 := by decide +kernel

private def box17503_12_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1719_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a8))).map Grid.toRows)
private def box17503_12_gram1719_run8 : Option (Grid 11) := box17503_12_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1719_run8_eq : (box17503_12_gram1719_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a8)) = box17503_12_gram1719_run8 := by decide +kernel

private def box17503_12_gram1719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1719_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a0))).map Grid.toRows)
private def box17503_12_gram1719_run16 : Option (Grid 11) := box17503_12_gram1719_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1719_run16_eq : (box17503_12_gram1719_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a0)) = box17503_12_gram1719_run16 := by decide +kernel

private def box17503_12_gram1719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1719_run16.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a285))).map Grid.toRows)
private def box17503_12_gram1719_run24 : Option (Grid 11) := box17503_12_gram1719_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1719_run24_eq : (box17503_12_gram1719_run16.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a285)) = box17503_12_gram1719_run24 := by decide +kernel

private def box17503_12_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1719_run24.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a8))).map Grid.toRows)
private def box17503_12_gram1719_run32 : Option (Grid 11) := box17503_12_gram1719_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1719_run32_eq : (box17503_12_gram1719_run24.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a8)) = box17503_12_gram1719_run32 := by decide +kernel

private theorem box17503_12_gram1719_run : box17503_12_gram1718_left.bind (run row17503Orientation.signs 40 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a853a851a850a89184918384a1a381a081) = box17503_12_gram1719_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a853a851a850a89184918384a1a381a081 box17503_12_gram1719_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a8 box17503_12_gram1719_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a0 box17503_12_gram1719_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a285 box17503_12_gram1719_run24_eq (box17503_12_gram1719_run32_eq))))

def box17503_12_gram1719 : Tree 11 := .close 40 0x40988094905240a1a041849095a890a840989052a98092859052a94182a0a2859285918382a0a28582a0a285954382a093a854a143814081a251a941215095a853a851a850a89184918384a1a381a081
private theorem box17503_12_gram1719_checked : box17503_12_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1718_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1719_run (by decide +kernel)

private def box17503_12_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1718_right.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a870a850a8a285918487a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1720_run0 : Option (Grid 11) := box17503_12_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run0_eq : (box17503_12_gram1718_right.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a870a850a8a285918487a184a1a381a081)) = box17503_12_gram1720_run0 := by decide +kernel

private def box17503_12_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run0.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1720_run8 : Option (Grid 11) := box17503_12_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run8_eq : (box17503_12_gram1720_run0.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a8)) = box17503_12_gram1720_run8 := by decide +kernel

private def box17503_12_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run8.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183))).map Grid.toRows)
private def box17503_12_gram1720_run16 : Option (Grid 11) := box17503_12_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run16_eq : (box17503_12_gram1720_run8.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183)) = box17503_12_gram1720_run16 := by decide +kernel

private def box17503_12_gram1720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run16.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a941))).map Grid.toRows)
private def box17503_12_gram1720_run24 : Option (Grid 11) := box17503_12_gram1720_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run24_eq : (box17503_12_gram1720_run16.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a941)) = box17503_12_gram1720_run24 := by decide +kernel

private def box17503_12_gram1720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run24.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0))).map Grid.toRows)
private def box17503_12_gram1720_run32 : Option (Grid 11) := box17503_12_gram1720_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run32_eq : (box17503_12_gram1720_run24.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0)) = box17503_12_gram1720_run32 := by decide +kernel

private def box17503_12_gram1720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run32.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a0))).map Grid.toRows)
private def box17503_12_gram1720_run40 : Option (Grid 11) := box17503_12_gram1720_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run40_eq : (box17503_12_gram1720_run32.bind (run row17503Orientation.signs 8 0x92a8a2856072906282a07296a2859285607282a0)) = box17503_12_gram1720_run40 := by decide +kernel

private def box17503_12_gram1720_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_run40.bind (run row17503Orientation.signs 2 0x92a8a285))).map Grid.toRows)
private def box17503_12_gram1720_run48 : Option (Grid 11) := box17503_12_gram1720_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1720_run48_eq : (box17503_12_gram1720_run40.bind (run row17503Orientation.signs 2 0x92a8a285)) = box17503_12_gram1720_run48 := by decide +kernel

private theorem box17503_12_gram1720_run : box17503_12_gram1718_right.bind (run row17503Orientation.signs 50 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a870a850a8a285918487a184a1a381a081) = box17503_12_gram1720_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a870a850a8a285918487a184a1a381a081 box17503_12_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a8 box17503_12_gram1720_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183 box17503_12_gram1720_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a941 box17503_12_gram1720_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0 box17503_12_gram1720_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a2856072906282a07296a2859285607282a0 box17503_12_gram1720_run40_eq (box17503_12_gram1720_run48_eq))))))

private def box17503_12_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1720_run48 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1720_left : Option (Grid 11) := box17503_12_gram1720_leftRows.map Grid.ofRows
private theorem box17503_12_gram1720_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1720_run48 0 0 1 10 (131456694272336) false = box17503_12_gram1720_left := by decide +kernel

private def box17503_12_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1720_run48 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1720_right : Option (Grid 11) := box17503_12_gram1720_rightRows.map Grid.ofRows
private theorem box17503_12_gram1720_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1720_run48 0 0 1 10 (131456694272336) true = box17503_12_gram1720_right := by decide +kernel

private def box17503_12_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a892a851a890a84098906284a140a1a081a94182a0a980))).map Grid.toRows)
private def box17503_12_gram1721_run0 : Option (Grid 11) := box17503_12_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1721_run0_eq : (box17503_12_gram1720_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a892a851a890a84098906284a140a1a081a94182a0a980)) = box17503_12_gram1721_run0 := by decide +kernel

private def box17503_12_gram1721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1721_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a892a851a890a8))).map Grid.toRows)
private def box17503_12_gram1721_run8 : Option (Grid 11) := box17503_12_gram1721_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1721_run8_eq : (box17503_12_gram1721_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a892a851a890a8)) = box17503_12_gram1721_run8 := by decide +kernel

private def box17503_12_gram1721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1721_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram1721_run16 : Option (Grid 11) := box17503_12_gram1721_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1721_run16_eq : (box17503_12_gram1721_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram1721_run16 := by decide +kernel

private theorem box17503_12_gram1721_run : box17503_12_gram1720_left.bind (run row17503Orientation.signs 18 0x8094905250a140a1a041849095a892a851a890a84098906284a140a1a081a94182a0a980) = box17503_12_gram1721_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905250a140a1a041849095a892a851a890a84098906284a140a1a081a94182a0a980 box17503_12_gram1721_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905250a140a1a041849095a892a851a890a8 box17503_12_gram1721_run8_eq (box17503_12_gram1721_run16_eq))

def box17503_12_gram1721 : Tree 11 := .close 18 0x8094905250a140a1a041849095a892a851a890a84098906284a140a1a081a94182a0a980
private theorem box17503_12_gram1721_checked : box17503_12_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1720_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1721_run (by decide +kernel)

private def box17503_12_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1720_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490954095a892a851a890a850a84098906284a154a140a1a081a94182a0a980))).map Grid.toRows)
private def box17503_12_gram1722_run0 : Option (Grid 11) := box17503_12_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1722_run0_eq : (box17503_12_gram1720_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490954095a892a851a890a850a84098906284a154a140a1a081a94182a0a980)) = box17503_12_gram1722_run0 := by decide +kernel

private def box17503_12_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1722_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490954095a892a851a890a850a84098))).map Grid.toRows)
private def box17503_12_gram1722_run8 : Option (Grid 11) := box17503_12_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1722_run8_eq : (box17503_12_gram1722_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490954095a892a851a890a850a84098)) = box17503_12_gram1722_run8 := by decide +kernel

private def box17503_12_gram1722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1722_run8.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041))).map Grid.toRows)
private def box17503_12_gram1722_run16 : Option (Grid 11) := box17503_12_gram1722_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1722_run16_eq : (box17503_12_gram1722_run8.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041)) = box17503_12_gram1722_run16 := by decide +kernel

private theorem box17503_12_gram1722_run : box17503_12_gram1720_right.bind (run row17503Orientation.signs 21 0x8094905250a140a1a0418490954095a892a851a890a850a84098906284a154a140a1a081a94182a0a980) = box17503_12_gram1722_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905250a140a1a0418490954095a892a851a890a850a84098906284a154a140a1a081a94182a0a980 box17503_12_gram1722_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a140a1a0418490954095a892a851a890a850a84098 box17503_12_gram1722_run8_eq (box17503_12_gram1722_run16_eq))

def box17503_12_gram1722 : Tree 11 := .close 21 0x8094905250a140a1a0418490954095a892a851a890a850a84098906284a154a140a1a081a94182a0a980
private theorem box17503_12_gram1722_checked : box17503_12_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1720_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1722_run (by decide +kernel)

def box17503_12_gram1720 : Tree 11 := .split 50 0x92a8a2856072906282a07296a2859285607282a07296a285928582a097a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a28582a09183954354a14381a251215093a853a851a870a850a8a285918487a184a1a381a081 1 10 (131456694272336) box17503_12_gram1721 box17503_12_gram1722
private theorem box17503_12_gram1720_checked : box17503_12_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1718_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1720_run box17503_12_gram1720_left_eq box17503_12_gram1720_right_eq box17503_12_gram1721_checked box17503_12_gram1722_checked

def box17503_12_gram1718 : Tree 11 := .split 13 0x93a8a941918393a8a94191839031918487a384a1a38193818031 8 10 (-32039551703678) box17503_12_gram1719 box17503_12_gram1720
private theorem box17503_12_gram1718_checked : box17503_12_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1717_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1718_run box17503_12_gram1718_left_eq box17503_12_gram1718_right_eq box17503_12_gram1719_checked box17503_12_gram1720_checked

private def box17503_12_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1717_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a94190a4918340a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1723_run0 : Option (Grid 11) := box17503_12_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1723_run0_eq : (box17503_12_gram1717_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a94190a4918340a1a3819381a0818031)) = box17503_12_gram1723_run0 := by decide +kernel

private def box17503_12_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1723_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a89381))).map Grid.toRows)
private def box17503_12_gram1723_run8 : Option (Grid 11) := box17503_12_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1723_run8_eq : (box17503_12_gram1723_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a89381)) = box17503_12_gram1723_run8 := by decide +kernel

private theorem box17503_12_gram1723_run : box17503_12_gram1717_right.bind (run row17503Orientation.signs 13 0x93a8a941918393a89381a94190a4918340a1a3819381a0818031) = box17503_12_gram1723_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a89381a94190a4918340a1a3819381a0818031 box17503_12_gram1723_run0_eq (box17503_12_gram1723_run8_eq)

private def box17503_12_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1723_run8 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1723_left : Option (Grid 11) := box17503_12_gram1723_leftRows.map Grid.ofRows
private theorem box17503_12_gram1723_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1723_run8 0 0 8 10 (-32039551703678) false = box17503_12_gram1723_left := by decide +kernel

private def box17503_12_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1723_run8 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1723_right : Option (Grid 11) := box17503_12_gram1723_rightRows.map Grid.ofRows
private theorem box17503_12_gram1723_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1723_run8 0 0 8 10 (-32039551703678) true = box17503_12_gram1723_right := by decide +kernel

private def box17503_12_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1723_left.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a851a890a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1724_run0 : Option (Grid 11) := box17503_12_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1724_run0_eq : (box17503_12_gram1723_left.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a851a890a850a89184918384a1a381a081)) = box17503_12_gram1724_run0 := by decide +kernel

private def box17503_12_gram1724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1724_run0.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a8))).map Grid.toRows)
private def box17503_12_gram1724_run8 : Option (Grid 11) := box17503_12_gram1724_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1724_run8_eq : (box17503_12_gram1724_run0.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a8)) = box17503_12_gram1724_run8 := by decide +kernel

private def box17503_12_gram1724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1724_run8.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a0))).map Grid.toRows)
private def box17503_12_gram1724_run16 : Option (Grid 11) := box17503_12_gram1724_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1724_run16_eq : (box17503_12_gram1724_run8.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a0)) = box17503_12_gram1724_run16 := by decide +kernel

private def box17503_12_gram1724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1724_run16.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381))).map Grid.toRows)
private def box17503_12_gram1724_run24 : Option (Grid 11) := box17503_12_gram1724_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1724_run24_eq : (box17503_12_gram1724_run16.bind (run row17503Orientation.signs 8 0x905290a19251a94121a0913095a893a890a850a891a4a9434381)) = box17503_12_gram1724_run24 := by decide +kernel

private def box17503_12_gram1724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1724_run24.bind (run row17503Orientation.signs 5 0x905290a19251a94121a0))).map Grid.toRows)
private def box17503_12_gram1724_run32 : Option (Grid 11) := box17503_12_gram1724_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1724_run32_eq : (box17503_12_gram1724_run24.bind (run row17503Orientation.signs 5 0x905290a19251a94121a0)) = box17503_12_gram1724_run32 := by decide +kernel

private theorem box17503_12_gram1724_run : box17503_12_gram1723_left.bind (run row17503Orientation.signs 37 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a851a890a850a89184918384a1a381a081) = box17503_12_gram1724_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a851a890a850a89184918384a1a381a081 box17503_12_gram1724_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a8 box17503_12_gram1724_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a0 box17503_12_gram1724_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a19251a94121a0913095a893a890a850a891a4a9434381 box17503_12_gram1724_run24_eq (box17503_12_gram1724_run32_eq))))

def box17503_12_gram1724 : Tree 11 := .close 37 0x905290a19251a94121a0913095a893a890a850a891a4a9434381a0418490a98040989285905292a182a095a8954354a14381a251a941215053a851a890a850a89184918384a1a381a081
private theorem box17503_12_gram1724_checked : box17503_12_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1723_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1724_run (by decide +kernel)

private def box17503_12_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1723_right.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_12_gram1725_run0 : Option (Grid 11) := box17503_12_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1725_run0_eq : (box17503_12_gram1723_right.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_12_gram1725_run0 := by decide +kernel

private theorem box17503_12_gram1725_run : box17503_12_gram1723_right.bind (run row17503Orientation.signs 3 0x93a8a9419183) = box17503_12_gram1725_run0 :=
  box17503_12_gram1725_run0_eq

private def box17503_12_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1725_run0 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1725_left : Option (Grid 11) := box17503_12_gram1725_leftRows.map Grid.ofRows
private theorem box17503_12_gram1725_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1725_run0 0 0 1 10 (131456694272336) false = box17503_12_gram1725_left := by decide +kernel

private def box17503_12_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1725_run0 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1725_right : Option (Grid 11) := box17503_12_gram1725_rightRows.map Grid.ofRows
private theorem box17503_12_gram1725_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1725_run0 0 0 1 10 (131456694272336) true = box17503_12_gram1725_right := by decide +kernel

private def box17503_12_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1725_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a8954354a192a14381a251a94153a851a890a850a843989184918384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1726_run0 : Option (Grid 11) := box17503_12_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1726_run0_eq : (box17503_12_gram1725_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a8954354a192a14381a251a94153a851a890a850a843989184918384a140a1a381a081)) = box17503_12_gram1726_run0 := by decide +kernel

private def box17503_12_gram1726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1726_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a8954354a192a14381a251a94153a851a890a8))).map Grid.toRows)
private def box17503_12_gram1726_run8 : Option (Grid 11) := box17503_12_gram1726_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1726_run8_eq : (box17503_12_gram1726_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a8954354a192a14381a251a94153a851a890a8)) = box17503_12_gram1726_run8 := by decide +kernel

private def box17503_12_gram1726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1726_run8.bind (run row17503Orientation.signs 6 0x80944093905295a893a89543))).map Grid.toRows)
private def box17503_12_gram1726_run16 : Option (Grid 11) := box17503_12_gram1726_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1726_run16_eq : (box17503_12_gram1726_run8.bind (run row17503Orientation.signs 6 0x80944093905295a893a89543)) = box17503_12_gram1726_run16 := by decide +kernel

private theorem box17503_12_gram1726_run : box17503_12_gram1725_left.bind (run row17503Orientation.signs 22 0x80944093905295a893a8954354a192a14381a251a94153a851a890a850a843989184918384a140a1a381a081) = box17503_12_gram1726_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80944093905295a893a8954354a192a14381a251a94153a851a890a850a843989184918384a140a1a381a081 box17503_12_gram1726_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905295a893a8954354a192a14381a251a94153a851a890a8 box17503_12_gram1726_run8_eq (box17503_12_gram1726_run16_eq))

def box17503_12_gram1726 : Tree 11 := .close 22 0x80944093905295a893a8954354a192a14381a251a94153a851a890a850a843989184918384a140a1a381a081
private theorem box17503_12_gram1726_checked : box17503_12_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1725_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1726_run (by decide +kernel)

private def box17503_12_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1725_right.bind (run row17503Orientation.signs 8 0x80944093905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a081))).map Grid.toRows)
private def box17503_12_gram1727_run0 : Option (Grid 11) := box17503_12_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1727_run0_eq : (box17503_12_gram1725_right.bind (run row17503Orientation.signs 8 0x80944093905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a081)) = box17503_12_gram1727_run0 := by decide +kernel

private def box17503_12_gram1727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1727_run0.bind (run row17503Orientation.signs 8 0x80944093905295a8954354a192a14381a251a94153a8))).map Grid.toRows)
private def box17503_12_gram1727_run8 : Option (Grid 11) := box17503_12_gram1727_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1727_run8_eq : (box17503_12_gram1727_run0.bind (run row17503Orientation.signs 8 0x80944093905295a8954354a192a14381a251a94153a8)) = box17503_12_gram1727_run8 := by decide +kernel

private def box17503_12_gram1727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1727_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_12_gram1727_run16 : Option (Grid 11) := box17503_12_gram1727_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1727_run16_eq : (box17503_12_gram1727_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_12_gram1727_run16 := by decide +kernel

private theorem box17503_12_gram1727_run : box17503_12_gram1725_right.bind (run row17503Orientation.signs 19 0x80944093905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a081) = box17503_12_gram1727_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80944093905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a081 box17503_12_gram1727_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905295a8954354a192a14381a251a94153a8 box17503_12_gram1727_run8_eq (box17503_12_gram1727_run16_eq))

def box17503_12_gram1727 : Tree 11 := .close 19 0x80944093905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a081
private theorem box17503_12_gram1727_checked : box17503_12_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1725_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1727_run (by decide +kernel)

def box17503_12_gram1725 : Tree 11 := .split 3 0x93a8a9419183 1 10 (131456694272336) box17503_12_gram1726 box17503_12_gram1727
private theorem box17503_12_gram1725_checked : box17503_12_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1723_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1725_run box17503_12_gram1725_left_eq box17503_12_gram1725_right_eq box17503_12_gram1726_checked box17503_12_gram1727_checked

def box17503_12_gram1723 : Tree 11 := .split 13 0x93a8a941918393a89381a94190a4918340a1a3819381a0818031 8 10 (-32039551703678) box17503_12_gram1724 box17503_12_gram1725
private theorem box17503_12_gram1723_checked : box17503_12_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1717_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1723_run box17503_12_gram1723_left_eq box17503_12_gram1723_right_eq box17503_12_gram1724_checked box17503_12_gram1725_checked

def box17503_12_gram1717 : Tree 11 := .split 0 0x0 1 8 (187740317091245) box17503_12_gram1718 box17503_12_gram1723
private theorem box17503_12_gram1717_checked : box17503_12_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1705_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1717_run box17503_12_gram1717_left_eq box17503_12_gram1717_right_eq box17503_12_gram1718_checked box17503_12_gram1723_checked

def box17503_12_gram1705 : Tree 11 := .split 1 0x9183 8 10 (-38253123114219) box17503_12_gram1706 box17503_12_gram1717
theorem box17503_12_gram1705_checked : box17503_12_gram1705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1704_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1705_run box17503_12_gram1705_left_eq box17503_12_gram1705_right_eq box17503_12_gram1706_checked box17503_12_gram1717_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

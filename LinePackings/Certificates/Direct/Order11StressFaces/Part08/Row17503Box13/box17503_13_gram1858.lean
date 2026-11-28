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
private def box17503_13_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1832_right.bind (run row17503Orientation.signs 4 0x938191a451a49183))).map Grid.toRows)
private def box17503_13_gram1858_run0 : Option (Grid 11) := box17503_13_gram1858_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1858_run0_eq : (box17503_13_gram1832_right.bind (run row17503Orientation.signs 4 0x938191a451a49183)) = box17503_13_gram1858_run0 := by decide +kernel

private theorem box17503_13_gram1858_run : box17503_13_gram1832_right.bind (run row17503Orientation.signs 4 0x938191a451a49183) = box17503_13_gram1858_run0 :=
  box17503_13_gram1858_run0_eq

private def box17503_13_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1858_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1858_left : Option (Grid 11) := box17503_13_gram1858_leftRows.map Grid.ofRows
private theorem box17503_13_gram1858_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1858_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1858_left := by decide +kernel

private def box17503_13_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1858_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1858_right : Option (Grid 11) := box17503_13_gram1858_rightRows.map Grid.ofRows
private theorem box17503_13_gram1858_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1858_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1858_right := by decide +kernel

private def box17503_13_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1858_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_13_gram1859_run0 : Option (Grid 11) := box17503_13_gram1859_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1859_run0_eq : (box17503_13_gram1858_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_13_gram1859_run0 := by decide +kernel

private theorem box17503_13_gram1859_run : box17503_13_gram1858_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_13_gram1859_run0 :=
  box17503_13_gram1859_run0_eq

private def box17503_13_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1859_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1859_left : Option (Grid 11) := box17503_13_gram1859_leftRows.map Grid.ofRows
private theorem box17503_13_gram1859_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1859_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1859_left := by decide +kernel

private def box17503_13_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1859_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1859_right : Option (Grid 11) := box17503_13_gram1859_rightRows.map Grid.ofRows
private theorem box17503_13_gram1859_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1859_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1859_right := by decide +kernel

private def box17503_13_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1859_left.bind (run row17503Orientation.signs 8 0x954354a14381903193a853a851a884a1a38150818031))).map Grid.toRows)
private def box17503_13_gram1860_run0 : Option (Grid 11) := box17503_13_gram1860_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1860_run0_eq : (box17503_13_gram1859_left.bind (run row17503Orientation.signs 8 0x954354a14381903193a853a851a884a1a38150818031)) = box17503_13_gram1860_run0 := by decide +kernel

private def box17503_13_gram1860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1860_run0.bind (run row17503Orientation.signs 3 0x954354a14381))).map Grid.toRows)
private def box17503_13_gram1860_run8 : Option (Grid 11) := box17503_13_gram1860_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1860_run8_eq : (box17503_13_gram1860_run0.bind (run row17503Orientation.signs 3 0x954354a14381)) = box17503_13_gram1860_run8 := by decide +kernel

private theorem box17503_13_gram1860_run : box17503_13_gram1859_left.bind (run row17503Orientation.signs 11 0x954354a14381903193a853a851a884a1a38150818031) = box17503_13_gram1860_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a14381903193a853a851a884a1a38150818031 box17503_13_gram1860_run0_eq (box17503_13_gram1860_run8_eq)

private def box17503_13_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1860_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1860_left : Option (Grid 11) := box17503_13_gram1860_leftRows.map Grid.ofRows
private theorem box17503_13_gram1860_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1860_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1860_left := by decide +kernel

private def box17503_13_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1860_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1860_right : Option (Grid 11) := box17503_13_gram1860_rightRows.map Grid.ofRows
private theorem box17503_13_gram1860_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1860_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1860_right := by decide +kernel

private def box17503_13_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1860_left.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a251215093a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1861_run0 : Option (Grid 11) := box17503_13_gram1861_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run0_eq : (box17503_13_gram1860_left.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a251215093a851a850a8a94384a140a1a381a081)) = box17503_13_gram1861_run0 := by decide +kernel

private def box17503_13_gram1861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run0.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a2512150))).map Grid.toRows)
private def box17503_13_gram1861_run8 : Option (Grid 11) := box17503_13_gram1861_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run8_eq : (box17503_13_gram1861_run0.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a2512150)) = box17503_13_gram1861_run8 := by decide +kernel

private def box17503_13_gram1861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run8.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a8))).map Grid.toRows)
private def box17503_13_gram1861_run16 : Option (Grid 11) := box17503_13_gram1861_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run16_eq : (box17503_13_gram1861_run8.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a8)) = box17503_13_gram1861_run16 := by decide +kernel

private def box17503_13_gram1861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run16.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a943))).map Grid.toRows)
private def box17503_13_gram1861_run24 : Option (Grid 11) := box17503_13_gram1861_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run24_eq : (box17503_13_gram1861_run16.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a943)) = box17503_13_gram1861_run24 := by decide +kernel

private def box17503_13_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run24.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8))).map Grid.toRows)
private def box17503_13_gram1861_run32 : Option (Grid 11) := box17503_13_gram1861_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run32_eq : (box17503_13_gram1861_run24.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8)) = box17503_13_gram1861_run32 := by decide +kernel

private def box17503_13_gram1861_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run32.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381))).map Grid.toRows)
private def box17503_13_gram1861_run40 : Option (Grid 11) := box17503_13_gram1861_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run40_eq : (box17503_13_gram1861_run32.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381)) = box17503_13_gram1861_run40 := by decide +kernel

private def box17503_13_gram1861_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run40.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a943))).map Grid.toRows)
private def box17503_13_gram1861_run48 : Option (Grid 11) := box17503_13_gram1861_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run48_eq : (box17503_13_gram1861_run40.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a943)) = box17503_13_gram1861_run48 := by decide +kernel

private def box17503_13_gram1861_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run48.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285))).map Grid.toRows)
private def box17503_13_gram1861_run56 : Option (Grid 11) := box17503_13_gram1861_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run56_eq : (box17503_13_gram1861_run48.bind (run row17503Orientation.signs 8 0x95a882959285a94390524381849095a893a89285)) = box17503_13_gram1861_run56 := by decide +kernel

private def box17503_13_gram1861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_run56.bind (run row17503Orientation.signs 2 0x95a88295))).map Grid.toRows)
private def box17503_13_gram1861_run64 : Option (Grid 11) := box17503_13_gram1861_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1861_run64_eq : (box17503_13_gram1861_run56.bind (run row17503Orientation.signs 2 0x95a88295)) = box17503_13_gram1861_run64 := by decide +kernel

private theorem box17503_13_gram1861_run : box17503_13_gram1860_left.bind (run row17503Orientation.signs 66 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a251215093a851a850a8a94384a140a1a381a081) = box17503_13_gram1861_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a251215093a851a850a8a94384a140a1a381a081 box17503_13_gram1861_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a2512150 box17503_13_gram1861_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a8 box17503_13_gram1861_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a943 box17503_13_gram1861_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8 box17503_13_gram1861_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381 box17503_13_gram1861_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a943 box17503_13_gram1861_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x95a882959285a94390524381849095a893a89285 box17503_13_gram1861_run56_eq (box17503_13_gram1861_run64_eq))))))))

private def box17503_13_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1861_run64 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1861_left : Option (Grid 11) := box17503_13_gram1861_leftRows.map Grid.ofRows
private theorem box17503_13_gram1861_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1861_run64 0 0 8 10 (-45513267984447) false = box17503_13_gram1861_left := by decide +kernel

private def box17503_13_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1861_run64 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1861_right : Option (Grid 11) := box17503_13_gram1861_rightRows.map Grid.ofRows
private theorem box17503_13_gram1861_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1861_run64 0 0 8 10 (-45513267984447) true = box17503_13_gram1861_right := by decide +kernel

private def box17503_13_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_left.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a9439043905284a140a1a3814381a0818490))).map Grid.toRows)
private def box17503_13_gram1862_run0 : Option (Grid 11) := box17503_13_gram1862_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run0_eq : (box17503_13_gram1861_left.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a9439043905284a140a1a3814381a0818490)) = box17503_13_gram1862_run0 := by decide +kernel

private def box17503_13_gram1862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1862_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a943))).map Grid.toRows)
private def box17503_13_gram1862_run8 : Option (Grid 11) := box17503_13_gram1862_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run8_eq : (box17503_13_gram1862_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a943)) = box17503_13_gram1862_run8 := by decide +kernel

private def box17503_13_gram1862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1862_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a8))).map Grid.toRows)
private def box17503_13_gram1862_run16 : Option (Grid 11) := box17503_13_gram1862_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run16_eq : (box17503_13_gram1862_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a8)) = box17503_13_gram1862_run16 := by decide +kernel

private def box17503_13_gram1862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1862_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043))).map Grid.toRows)
private def box17503_13_gram1862_run24 : Option (Grid 11) := box17503_13_gram1862_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run24_eq : (box17503_13_gram1862_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043)) = box17503_13_gram1862_run24 := by decide +kernel

private def box17503_13_gram1862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1862_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0))).map Grid.toRows)
private def box17503_13_gram1862_run32 : Option (Grid 11) := box17503_13_gram1862_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run32_eq : (box17503_13_gram1862_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0)) = box17503_13_gram1862_run32 := by decide +kernel

private def box17503_13_gram1862_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1862_run32.bind (run row17503Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17503_13_gram1862_run40 : Option (Grid 11) := box17503_13_gram1862_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1862_run40_eq : (box17503_13_gram1862_run32.bind (run row17503Orientation.signs 1 0x1053)) = box17503_13_gram1862_run40 := by decide +kernel

private theorem box17503_13_gram1862_run : box17503_13_gram1861_left.bind (run row17503Orientation.signs 41 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a9439043905284a140a1a3814381a0818490) = box17503_13_gram1862_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a9439043905284a140a1a3814381a0818490 box17503_13_gram1862_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a943 box17503_13_gram1862_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a8 box17503_13_gram1862_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043 box17503_13_gram1862_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x1053509292a190a150a1a251a941a04121a0 box17503_13_gram1862_run32_eq (box17503_13_gram1862_run40_eq)))))

def box17503_13_gram1862 : Tree 11 := .close 41 0x1053509292a190a150a1a251a941a04121a0a9809140a0984098a2859184a9439043905292a14381a25184902150913095a893a853a851a850a88295a2859184a9439043905284a140a1a3814381a0818490
private theorem box17503_13_gram1862_checked : box17503_13_gram1862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1861_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1862_run (by decide +kernel)

private def box17503_13_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1861_right.bind (run row17503Orientation.signs 8 0x80944093905240a1a04195a893a850a8409884a1a081))).map Grid.toRows)
private def box17503_13_gram1863_run0 : Option (Grid 11) := box17503_13_gram1863_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1863_run0_eq : (box17503_13_gram1861_right.bind (run row17503Orientation.signs 8 0x80944093905240a1a04195a893a850a8409884a1a081)) = box17503_13_gram1863_run0 := by decide +kernel

private def box17503_13_gram1863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1863_run0.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_13_gram1863_run8 : Option (Grid 11) := box17503_13_gram1863_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1863_run8_eq : (box17503_13_gram1863_run0.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_13_gram1863_run8 := by decide +kernel

private theorem box17503_13_gram1863_run : box17503_13_gram1861_right.bind (run row17503Orientation.signs 11 0x80944093905240a1a04195a893a850a8409884a1a081) = box17503_13_gram1863_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x80944093905240a1a04195a893a850a8409884a1a081 box17503_13_gram1863_run0_eq (box17503_13_gram1863_run8_eq)

def box17503_13_gram1863 : Tree 11 := .close 11 0x80944093905240a1a04195a893a850a8409884a1a081
private theorem box17503_13_gram1863_checked : box17503_13_gram1863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1861_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1863_run (by decide +kernel)

def box17503_13_gram1861 : Tree 11 := .split 66 0x95a882959285a94390524381849095a893a89285a94390524381849095a893a89285a94390524381849095a89285a94390524381849095a893a8a94390524381849095a89285a94390524381849095a893a8a94390524381849095a8a9439052928595a893a8a94382a093a8a9434381a251215093a851a850a8a94384a140a1a381a081 8 10 (-45513267984447) box17503_13_gram1862 box17503_13_gram1863
private theorem box17503_13_gram1861_checked : box17503_13_gram1861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1860_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1861_run box17503_13_gram1861_left_eq box17503_13_gram1861_right_eq box17503_13_gram1862_checked box17503_13_gram1863_checked

private def box17503_13_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1860_right.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1864_run0 : Option (Grid 11) := box17503_13_gram1864_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run0_eq : (box17503_13_gram1860_right.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_13_gram1864_run0 := by decide +kernel

private def box17503_13_gram1864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run0.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1864_run8 : Option (Grid 11) := box17503_13_gram1864_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run8_eq : (box17503_13_gram1864_run0.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a8)) = box17503_13_gram1864_run8 := by decide +kernel

private def box17503_13_gram1864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run8.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4))).map Grid.toRows)
private def box17503_13_gram1864_run16 : Option (Grid 11) := box17503_13_gram1864_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run16_eq : (box17503_13_gram1864_run8.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4)) = box17503_13_gram1864_run16 := by decide +kernel

private def box17503_13_gram1864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run16.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285))).map Grid.toRows)
private def box17503_13_gram1864_run24 : Option (Grid 11) := box17503_13_gram1864_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run24_eq : (box17503_13_gram1864_run16.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285)) = box17503_13_gram1864_run24 := by decide +kernel

private def box17503_13_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run24.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a94350434381))).map Grid.toRows)
private def box17503_13_gram1864_run32 : Option (Grid 11) := box17503_13_gram1864_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run32_eq : (box17503_13_gram1864_run24.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a94350434381)) = box17503_13_gram1864_run32 := by decide +kernel

private def box17503_13_gram1864_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run32.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a943))).map Grid.toRows)
private def box17503_13_gram1864_run40 : Option (Grid 11) := box17503_13_gram1864_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run40_eq : (box17503_13_gram1864_run32.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a943)) = box17503_13_gram1864_run40 := by decide +kernel

private def box17503_13_gram1864_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run40.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a0418490))).map Grid.toRows)
private def box17503_13_gram1864_run48 : Option (Grid 11) := box17503_13_gram1864_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run48_eq : (box17503_13_gram1864_run40.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a0418490)) = box17503_13_gram1864_run48 := by decide +kernel

private def box17503_13_gram1864_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run48.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184))).map Grid.toRows)
private def box17503_13_gram1864_run56 : Option (Grid 11) := box17503_13_gram1864_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run56_eq : (box17503_13_gram1864_run48.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184)) = box17503_13_gram1864_run56 := by decide +kernel

private def box17503_13_gram1864_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run56.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a0))).map Grid.toRows)
private def box17503_13_gram1864_run64 : Option (Grid 11) := box17503_13_gram1864_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run64_eq : (box17503_13_gram1864_run56.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a0)) = box17503_13_gram1864_run64 := by decide +kernel

private def box17503_13_gram1864_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1864_run64.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a943))).map Grid.toRows)
private def box17503_13_gram1864_run72 : Option (Grid 11) := box17503_13_gram1864_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1864_run72_eq : (box17503_13_gram1864_run64.bind (run row17503Orientation.signs 8 0xa290a28082a9a298a09882959285a943)) = box17503_13_gram1864_run72 := by decide +kernel

private theorem box17503_13_gram1864_run : box17503_13_gram1860_right.bind (run row17503Orientation.signs 80 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a850a851a4a94384a154a140a1a381a081) = box17503_13_gram1864_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a850a851a4a94384a154a140a1a381a081 box17503_13_gram1864_run0_eq (run_from_eq row17503Orientation.signs 8 64 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a8 box17503_13_gram1864_run8_eq (run_from_eq row17503Orientation.signs 8 56 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4 box17503_13_gram1864_run16_eq (run_from_eq row17503Orientation.signs 8 48 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285 box17503_13_gram1864_run24_eq (run_from_eq row17503Orientation.signs 8 40 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a94350434381 box17503_13_gram1864_run32_eq (run_from_eq row17503Orientation.signs 8 32 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a943 box17503_13_gram1864_run40_eq (run_from_eq row17503Orientation.signs 8 24 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a0418490 box17503_13_gram1864_run48_eq (run_from_eq row17503Orientation.signs 8 16 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184 box17503_13_gram1864_run56_eq (run_from_eq row17503Orientation.signs 8 8 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a0 box17503_13_gram1864_run64_eq (box17503_13_gram1864_run72_eq)))))))))

def box17503_13_gram1864 : Tree 11 := .close 80 0xa290a28082a9a298a09882959285a9439043905292a150a14381a251a04182a021a08490a31095a893a84098a2859184a9435043905240a14381a251a04184902150913095a85098409882959285a9439043905295a893a89285a9435043438182a08490a285905295a893a882959285a943504354a1a25182a095a893a851a4a94354a14381a251215093a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_13_gram1864_checked : box17503_13_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1860_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1864_run (by decide +kernel)

def box17503_13_gram1860 : Tree 11 := .split 11 0x954354a14381903193a853a851a884a1a38150818031 1 10 (144535717181143) box17503_13_gram1861 box17503_13_gram1864
private theorem box17503_13_gram1860_checked : box17503_13_gram1860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1859_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1860_run box17503_13_gram1860_left_eq box17503_13_gram1860_right_eq box17503_13_gram1861_checked box17503_13_gram1864_checked

private def box17503_13_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1859_right.bind (run row17503Orientation.signs 8 0x954354a1a9419031503193a853a891a851a8a38143818031))).map Grid.toRows)
private def box17503_13_gram1865_run0 : Option (Grid 11) := box17503_13_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1865_run0_eq : (box17503_13_gram1859_right.bind (run row17503Orientation.signs 8 0x954354a1a9419031503193a853a891a851a8a38143818031)) = box17503_13_gram1865_run0 := by decide +kernel

private def box17503_13_gram1865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1865_run0.bind (run row17503Orientation.signs 4 0x954354a1a9419031))).map Grid.toRows)
private def box17503_13_gram1865_run8 : Option (Grid 11) := box17503_13_gram1865_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1865_run8_eq : (box17503_13_gram1865_run0.bind (run row17503Orientation.signs 4 0x954354a1a9419031)) = box17503_13_gram1865_run8 := by decide +kernel

private theorem box17503_13_gram1865_run : box17503_13_gram1859_right.bind (run row17503Orientation.signs 12 0x954354a1a9419031503193a853a891a851a8a38143818031) = box17503_13_gram1865_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a1a9419031503193a853a891a851a8a38143818031 box17503_13_gram1865_run0_eq (box17503_13_gram1865_run8_eq)

private def box17503_13_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1865_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1865_left : Option (Grid 11) := box17503_13_gram1865_leftRows.map Grid.ofRows
private theorem box17503_13_gram1865_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1865_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1865_left := by decide +kernel

private def box17503_13_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1865_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1865_right : Option (Grid 11) := box17503_13_gram1865_rightRows.map Grid.ofRows
private theorem box17503_13_gram1865_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1865_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1865_right := by decide +kernel

private def box17503_13_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1865_left.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381a251215093a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1866_run0 : Option (Grid 11) := box17503_13_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1866_run0_eq : (box17503_13_gram1865_left.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381a251215093a851a850a884a1a381a081)) = box17503_13_gram1866_run0 := by decide +kernel

private def box17503_13_gram1866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1866_run0.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381))).map Grid.toRows)
private def box17503_13_gram1866_run8 : Option (Grid 11) := box17503_13_gram1866_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1866_run8_eq : (box17503_13_gram1866_run0.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381)) = box17503_13_gram1866_run8 := by decide +kernel

private def box17503_13_gram1866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1866_run8.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a8))).map Grid.toRows)
private def box17503_13_gram1866_run16 : Option (Grid 11) := box17503_13_gram1866_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1866_run16_eq : (box17503_13_gram1866_run8.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a28595a8)) = box17503_13_gram1866_run16 := by decide +kernel

private def box17503_13_gram1866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1866_run16.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_13_gram1866_run24 : Option (Grid 11) := box17503_13_gram1866_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1866_run24_eq : (box17503_13_gram1866_run16.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_13_gram1866_run24 := by decide +kernel

private theorem box17503_13_gram1866_run : box17503_13_gram1865_left.bind (run row17503Orientation.signs 25 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381a251215093a851a850a884a1a381a081) = box17503_13_gram1866_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381a251215093a851a850a884a1a381a081 box17503_13_gram1866_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381 box17503_13_gram1866_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x82a5a25121a0a285a25121a08295a28595a8 box17503_13_gram1866_run16_eq (box17503_13_gram1866_run24_eq)))

private def box17503_13_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1866_run24 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1866_left : Option (Grid 11) := box17503_13_gram1866_leftRows.map Grid.ofRows
private theorem box17503_13_gram1866_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1866_run24 0 0 8 10 (-45513267984447) false = box17503_13_gram1866_left := by decide +kernel

private def box17503_13_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1866_run24 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1866_right : Option (Grid 11) := box17503_13_gram1866_rightRows.map Grid.ofRows
private theorem box17503_13_gram1866_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1866_run24 0 0 8 10 (-45513267984447) true = box17503_13_gram1866_right := by decide +kernel

private def box17503_13_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1866_left.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a851a850a89285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1867_run0 : Option (Grid 11) := box17503_13_gram1867_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run0_eq : (box17503_13_gram1866_left.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a851a850a89285a94384a140a1a381a081)) = box17503_13_gram1867_run0 := by decide +kernel

private def box17503_13_gram1867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a8))).map Grid.toRows)
private def box17503_13_gram1867_run8 : Option (Grid 11) := box17503_13_gram1867_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run8_eq : (box17503_13_gram1867_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a8)) = box17503_13_gram1867_run8 := by decide +kernel

private def box17503_13_gram1867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a943))).map Grid.toRows)
private def box17503_13_gram1867_run16 : Option (Grid 11) := box17503_13_gram1867_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run16_eq : (box17503_13_gram1867_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a943)) = box17503_13_gram1867_run16 := by decide +kernel

private def box17503_13_gram1867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041))).map Grid.toRows)
private def box17503_13_gram1867_run24 : Option (Grid 11) := box17503_13_gram1867_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run24_eq : (box17503_13_gram1867_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041)) = box17503_13_gram1867_run24 := by decide +kernel

private def box17503_13_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098))).map Grid.toRows)
private def box17503_13_gram1867_run32 : Option (Grid 11) := box17503_13_gram1867_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run32_eq : (box17503_13_gram1867_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098)) = box17503_13_gram1867_run32 := by decide +kernel

private def box17503_13_gram1867_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210))).map Grid.toRows)
private def box17503_13_gram1867_run40 : Option (Grid 11) := box17503_13_gram1867_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run40_eq : (box17503_13_gram1867_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a291a921a2903290a2809280213043104210)) = box17503_13_gram1867_run40 := by decide +kernel

private def box17503_13_gram1867_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1867_run40.bind (run row17503Orientation.signs 4 0x943292a142a1a291))).map Grid.toRows)
private def box17503_13_gram1867_run48 : Option (Grid 11) := box17503_13_gram1867_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1867_run48_eq : (box17503_13_gram1867_run40.bind (run row17503Orientation.signs 4 0x943292a142a1a291)) = box17503_13_gram1867_run48 := by decide +kernel

private theorem box17503_13_gram1867_run : box17503_13_gram1866_left.bind (run row17503Orientation.signs 52 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a851a850a89285a94384a140a1a381a081) = box17503_13_gram1867_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a851a850a89285a94384a140a1a381a081 box17503_13_gram1867_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a8 box17503_13_gram1867_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a943 box17503_13_gram1867_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041 box17503_13_gram1867_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098 box17503_13_gram1867_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a1a291a921a2903290a2809280213043104210 box17503_13_gram1867_run40_eq (box17503_13_gram1867_run48_eq))))))

def box17503_13_gram1867 : Tree 11 := .close 52 0x943292a142a1a291a921a2903290a2809280213043104210321082a932a993a892a890a8a298a098409882a5a384905292a1a251a9415041849091802150913095a850984098a9439043905254a14381503195a893a853a851a850a89285a94384a140a1a381a081
private theorem box17503_13_gram1867_checked : box17503_13_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1866_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1867_run (by decide +kernel)

private def box17503_13_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1866_right.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a882a5a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1868_run0 : Option (Grid 11) := box17503_13_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1868_run0_eq : (box17503_13_gram1866_right.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a882a5a94384a140a1a381a081a25121a0)) = box17503_13_gram1868_run0 := by decide +kernel

private def box17503_13_gram1868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1868_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a8))).map Grid.toRows)
private def box17503_13_gram1868_run8 : Option (Grid 11) := box17503_13_gram1868_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1868_run8_eq : (box17503_13_gram1868_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a8)) = box17503_13_gram1868_run8 := by decide +kernel

private def box17503_13_gram1868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1868_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251))).map Grid.toRows)
private def box17503_13_gram1868_run16 : Option (Grid 11) := box17503_13_gram1868_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1868_run16_eq : (box17503_13_gram1868_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251)) = box17503_13_gram1868_run16 := by decide +kernel

private def box17503_13_gram1868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1868_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210))).map Grid.toRows)
private def box17503_13_gram1868_run24 : Option (Grid 11) := box17503_13_gram1868_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1868_run24_eq : (box17503_13_gram1868_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a03290a280914043103210)) = box17503_13_gram1868_run24 := by decide +kernel

private def box17503_13_gram1868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1868_run24.bind (run row17503Orientation.signs 2 0xa932a251))).map Grid.toRows)
private def box17503_13_gram1868_run32 : Option (Grid 11) := box17503_13_gram1868_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1868_run32_eq : (box17503_13_gram1868_run24.bind (run row17503Orientation.signs 2 0xa932a251)) = box17503_13_gram1868_run32 := by decide +kernel

private theorem box17503_13_gram1868_run : box17503_13_gram1866_right.bind (run row17503Orientation.signs 34 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a882a5a94384a140a1a381a081a25121a0) = box17503_13_gram1868_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a882a5a94384a140a1a381a081a25121a0 box17503_13_gram1868_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a8 box17503_13_gram1868_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251 box17503_13_gram1868_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a251a941a34121a03290a280914043103210 box17503_13_gram1868_run24_eq (box17503_13_gram1868_run32_eq))))

def box17503_13_gram1868 : Tree 11 := .close 34 0xa932a251a941a34121a03290a280914043103210a09840988295928590439052a2519251503121a095a893a853a892a851a850a882a5a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1868_checked : box17503_13_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1866_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1868_run (by decide +kernel)

def box17503_13_gram1866 : Tree 11 := .split 25 0x82a5a25121a0a285a25121a08295a28595a882959285a94395a893a882a5a9434381a251215093a851a850a884a1a381a081 8 10 (-45513267984447) box17503_13_gram1867 box17503_13_gram1868
private theorem box17503_13_gram1866_checked : box17503_13_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1865_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1866_run box17503_13_gram1866_left_eq box17503_13_gram1866_right_eq box17503_13_gram1867_checked box17503_13_gram1868_checked

private def box17503_13_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1865_right.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a850a851a484a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram1869_run0 : Option (Grid 11) := box17503_13_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run0_eq : (box17503_13_gram1865_right.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a850a851a484a154a140a1a381a081a031)) = box17503_13_gram1869_run0 := by decide +kernel

private def box17503_13_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run0.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a8))).map Grid.toRows)
private def box17503_13_gram1869_run8 : Option (Grid 11) := box17503_13_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run8_eq : (box17503_13_gram1869_run0.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a8)) = box17503_13_gram1869_run8 := by decide +kernel

private def box17503_13_gram1869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run8.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a1))).map Grid.toRows)
private def box17503_13_gram1869_run16 : Option (Grid 11) := box17503_13_gram1869_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run16_eq : (box17503_13_gram1869_run8.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a1)) = box17503_13_gram1869_run16 := by decide +kernel

private def box17503_13_gram1869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run16.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a251903150312150))).map Grid.toRows)
private def box17503_13_gram1869_run24 : Option (Grid 11) := box17503_13_gram1869_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run24_eq : (box17503_13_gram1869_run16.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a251903150312150)) = box17503_13_gram1869_run24 := by decide +kernel

private def box17503_13_gram1869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run24.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a5))).map Grid.toRows)
private def box17503_13_gram1869_run32 : Option (Grid 11) := box17503_13_gram1869_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run32_eq : (box17503_13_gram1869_run24.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a5)) = box17503_13_gram1869_run32 := by decide +kernel

private def box17503_13_gram1869_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run32.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180))).map Grid.toRows)
private def box17503_13_gram1869_run40 : Option (Grid 11) := box17503_13_gram1869_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run40_eq : (box17503_13_gram1869_run32.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180)) = box17503_13_gram1869_run40 := by decide +kernel

private def box17503_13_gram1869_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run40.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a8))).map Grid.toRows)
private def box17503_13_gram1869_run48 : Option (Grid 11) := box17503_13_gram1869_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run48_eq : (box17503_13_gram1869_run40.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a8)) = box17503_13_gram1869_run48 := by decide +kernel

private def box17503_13_gram1869_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run48.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a051))).map Grid.toRows)
private def box17503_13_gram1869_run56 : Option (Grid 11) := box17503_13_gram1869_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run56_eq : (box17503_13_gram1869_run48.bind (run row17503Orientation.signs 8 0x205442935092905292a140a14381a251a051)) = box17503_13_gram1869_run56 := by decide +kernel

private def box17503_13_gram1869_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1869_run56.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_13_gram1869_run64 : Option (Grid 11) := box17503_13_gram1869_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1869_run64_eq : (box17503_13_gram1869_run56.bind (run row17503Orientation.signs 1 0x2054)) = box17503_13_gram1869_run64 := by decide +kernel

private theorem box17503_13_gram1869_run : box17503_13_gram1865_right.bind (run row17503Orientation.signs 65 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a850a851a484a154a140a1a381a081a031) = box17503_13_gram1869_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a850a851a484a154a140a1a381a081a031 box17503_13_gram1869_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a8 box17503_13_gram1869_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a1 box17503_13_gram1869_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a251903150312150 box17503_13_gram1869_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a5 box17503_13_gram1869_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180 box17503_13_gram1869_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a8 box17503_13_gram1869_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x205442935092905292a140a14381a251a051 box17503_13_gram1869_run56_eq (box17503_13_gram1869_run64_eq))))))))

def box17503_13_gram1869 : Tree 11 := .close 65 0x205442935092905292a140a14381a251a05190315021849091802130321032a995a893a8a2989052a2514251a94190319180215091305098905295a892a8509882a58295a94390524381a25190315031215095a893a884a591a451a4a943924354a192a14381a25142515031215093a851a850a851a484a154a140a1a381a081a031
private theorem box17503_13_gram1869_checked : box17503_13_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1865_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1869_run (by decide +kernel)

def box17503_13_gram1865 : Tree 11 := .split 12 0x954354a1a9419031503193a853a891a851a8a38143818031 1 10 (144535717181143) box17503_13_gram1866 box17503_13_gram1869
private theorem box17503_13_gram1865_checked : box17503_13_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1859_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1865_run box17503_13_gram1865_left_eq box17503_13_gram1865_right_eq box17503_13_gram1866_checked box17503_13_gram1869_checked

def box17503_13_gram1859 : Tree 11 := .split 2 0xa94191a8 1 8 (188213684013902) box17503_13_gram1860 box17503_13_gram1865
private theorem box17503_13_gram1859_checked : box17503_13_gram1859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1858_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1859_run box17503_13_gram1859_left_eq box17503_13_gram1859_right_eq box17503_13_gram1860_checked box17503_13_gram1865_checked

private def box17503_13_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1858_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1870_run0 : Option (Grid 11) := box17503_13_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1870_run0_eq : (box17503_13_gram1858_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1870_run0 := by decide +kernel

private theorem box17503_13_gram1870_run : box17503_13_gram1858_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1870_run0 :=
  box17503_13_gram1870_run0_eq

private def box17503_13_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1870_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1870_left : Option (Grid 11) := box17503_13_gram1870_leftRows.map Grid.ofRows
private theorem box17503_13_gram1870_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1870_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1870_left := by decide +kernel

private def box17503_13_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1870_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1870_right : Option (Grid 11) := box17503_13_gram1870_rightRows.map Grid.ofRows
private theorem box17503_13_gram1870_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1870_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1870_right := by decide +kernel

private def box17503_13_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1870_left.bind (run row17503Orientation.signs 8 0x4381a25193a851a884a1a3815081a94190318031))).map Grid.toRows)
private def box17503_13_gram1871_run0 : Option (Grid 11) := box17503_13_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1871_run0_eq : (box17503_13_gram1870_left.bind (run row17503Orientation.signs 8 0x4381a25193a851a884a1a3815081a94190318031)) = box17503_13_gram1871_run0 := by decide +kernel

private def box17503_13_gram1871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1871_run0.bind (run row17503Orientation.signs 2 0x4381a251))).map Grid.toRows)
private def box17503_13_gram1871_run8 : Option (Grid 11) := box17503_13_gram1871_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1871_run8_eq : (box17503_13_gram1871_run0.bind (run row17503Orientation.signs 2 0x4381a251)) = box17503_13_gram1871_run8 := by decide +kernel

private theorem box17503_13_gram1871_run : box17503_13_gram1870_left.bind (run row17503Orientation.signs 10 0x4381a25193a851a884a1a3815081a94190318031) = box17503_13_gram1871_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4381a25193a851a884a1a3815081a94190318031 box17503_13_gram1871_run0_eq (box17503_13_gram1871_run8_eq)

private def box17503_13_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1871_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1871_left : Option (Grid 11) := box17503_13_gram1871_leftRows.map Grid.ofRows
private theorem box17503_13_gram1871_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1871_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1871_left := by decide +kernel

private def box17503_13_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1871_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1871_right : Option (Grid 11) := box17503_13_gram1871_rightRows.map Grid.ofRows
private theorem box17503_13_gram1871_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1871_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1871_right := by decide +kernel

private def box17503_13_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1871_left.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a8a94384a1))).map Grid.toRows)
private def box17503_13_gram1872_run0 : Option (Grid 11) := box17503_13_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1872_run0_eq : (box17503_13_gram1871_left.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a8a94384a1)) = box17503_13_gram1872_run0 := by decide +kernel

private theorem box17503_13_gram1872_run : box17503_13_gram1871_left.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a8a94384a1) = box17503_13_gram1872_run0 :=
  box17503_13_gram1872_run0_eq

private def box17503_13_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1872_run0 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1872_left : Option (Grid 11) := box17503_13_gram1872_leftRows.map Grid.ofRows
private theorem box17503_13_gram1872_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1872_run0 0 0 8 10 (-33135461834859) false = box17503_13_gram1872_left := by decide +kernel

private def box17503_13_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1872_run0 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1872_right : Option (Grid 11) := box17503_13_gram1872_rightRows.map Grid.ofRows
private theorem box17503_13_gram1872_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1872_run0 0 0 8 10 (-33135461834859) true = box17503_13_gram1872_right := by decide +kernel

private def box17503_13_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1872_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a850a8a94340a1a381a081))).map Grid.toRows)
private def box17503_13_gram1873_run0 : Option (Grid 11) := box17503_13_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1873_run0_eq : (box17503_13_gram1872_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a850a8a94340a1a381a081)) = box17503_13_gram1873_run0 := by decide +kernel

private def box17503_13_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1873_run0.bind (run row17503Orientation.signs 3 0x4098905292a1))).map Grid.toRows)
private def box17503_13_gram1873_run8 : Option (Grid 11) := box17503_13_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1873_run8_eq : (box17503_13_gram1873_run0.bind (run row17503Orientation.signs 3 0x4098905292a1)) = box17503_13_gram1873_run8 := by decide +kernel

private theorem box17503_13_gram1873_run : box17503_13_gram1872_left.bind (run row17503Orientation.signs 11 0x4098905292a1a251215095a850a8a94340a1a381a081) = box17503_13_gram1873_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4098905292a1a251215095a850a8a94340a1a381a081 box17503_13_gram1873_run0_eq (box17503_13_gram1873_run8_eq)

def box17503_13_gram1873 : Tree 11 := .close 11 0x4098905292a1a251215095a850a8a94340a1a381a081
private theorem box17503_13_gram1873_checked : box17503_13_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1872_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1873_run (by decide +kernel)

private def box17503_13_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1872_right.bind (run row17503Orientation.signs 8 0x84104098905295a8954354a192a1a25151a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1874_run0 : Option (Grid 11) := box17503_13_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1874_run0_eq : (box17503_13_gram1872_right.bind (run row17503Orientation.signs 8 0x84104098905295a8954354a192a1a25151a850a89184a94384a140a1a381a081)) = box17503_13_gram1874_run0 := by decide +kernel

private def box17503_13_gram1874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1874_run0.bind (run row17503Orientation.signs 8 0x84104098905295a8954354a192a1a251))).map Grid.toRows)
private def box17503_13_gram1874_run8 : Option (Grid 11) := box17503_13_gram1874_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1874_run8_eq : (box17503_13_gram1874_run0.bind (run row17503Orientation.signs 8 0x84104098905295a8954354a192a1a251)) = box17503_13_gram1874_run8 := by decide +kernel

private theorem box17503_13_gram1874_run : box17503_13_gram1872_right.bind (run row17503Orientation.signs 16 0x84104098905295a8954354a192a1a25151a850a89184a94384a140a1a381a081) = box17503_13_gram1874_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84104098905295a8954354a192a1a25151a850a89184a94384a140a1a381a081 box17503_13_gram1874_run0_eq (box17503_13_gram1874_run8_eq)

def box17503_13_gram1874 : Tree 11 := .close 16 0x84104098905295a8954354a192a1a25151a850a89184a94384a140a1a381a081
private theorem box17503_13_gram1874_checked : box17503_13_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1872_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1874_run (by decide +kernel)

def box17503_13_gram1872 : Tree 11 := .split 8 0x954354a1438193a853a851a8a94384a1 8 10 (-33135461834859) box17503_13_gram1873 box17503_13_gram1874
private theorem box17503_13_gram1872_checked : box17503_13_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1871_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1872_run box17503_13_gram1872_left_eq box17503_13_gram1872_right_eq box17503_13_gram1873_checked box17503_13_gram1874_checked

private def box17503_13_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1871_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1875_run0 : Option (Grid 11) := box17503_13_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1875_run0_eq : (box17503_13_gram1871_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a850a851a4a94384a154a140a1a381a081)) = box17503_13_gram1875_run0 := by decide +kernel

private def box17503_13_gram1875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1875_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a8))).map Grid.toRows)
private def box17503_13_gram1875_run8 : Option (Grid 11) := box17503_13_gram1875_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1875_run8_eq : (box17503_13_gram1875_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a8)) = box17503_13_gram1875_run8 := by decide +kernel

private def box17503_13_gram1875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1875_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285))).map Grid.toRows)
private def box17503_13_gram1875_run16 : Option (Grid 11) := box17503_13_gram1875_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1875_run16_eq : (box17503_13_gram1875_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285)) = box17503_13_gram1875_run16 := by decide +kernel

private def box17503_13_gram1875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1875_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a041))).map Grid.toRows)
private def box17503_13_gram1875_run24 : Option (Grid 11) := box17503_13_gram1875_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1875_run24_eq : (box17503_13_gram1875_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a84098a943905240a14381a041)) = box17503_13_gram1875_run24 := by decide +kernel

private def box17503_13_gram1875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1875_run24.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041))).map Grid.toRows)
private def box17503_13_gram1875_run32 : Option (Grid 11) := box17503_13_gram1875_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1875_run32_eq : (box17503_13_gram1875_run24.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041)) = box17503_13_gram1875_run32 := by decide +kernel

private theorem box17503_13_gram1875_run : box17503_13_gram1871_right.bind (run row17503Orientation.signs 37 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a850a851a4a94384a154a140a1a381a081) = box17503_13_gram1875_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a850a851a4a94384a154a140a1a381a081 box17503_13_gram1875_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a8 box17503_13_gram1875_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285 box17503_13_gram1875_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905250a140a1a041849095a84098a943905240a14381a041 box17503_13_gram1875_run24_eq (box17503_13_gram1875_run32_eq))))

def box17503_13_gram1875 : Tree 11 := .close 37 0x9084905250a140a1a041849095a84098a943905240a14381a0418490409892859043905282a095a89285a943954354a14381a25182a093a853a850a851a4a94384a154a140a1a381a081
private theorem box17503_13_gram1875_checked : box17503_13_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1871_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1875_run (by decide +kernel)

def box17503_13_gram1871 : Tree 11 := .split 10 0x4381a25193a851a884a1a3815081a94190318031 1 10 (144535717181143) box17503_13_gram1872 box17503_13_gram1875
private theorem box17503_13_gram1871_checked : box17503_13_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1870_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1871_run box17503_13_gram1871_left_eq box17503_13_gram1871_right_eq box17503_13_gram1872_checked box17503_13_gram1875_checked

private def box17503_13_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1870_right.bind (run row17503Orientation.signs 8 0x215093a8a943438193a853a851a850a884a1a381a0815081a94190318031))).map Grid.toRows)
private def box17503_13_gram1876_run0 : Option (Grid 11) := box17503_13_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1876_run0_eq : (box17503_13_gram1870_right.bind (run row17503Orientation.signs 8 0x215093a8a943438193a853a851a850a884a1a381a0815081a94190318031)) = box17503_13_gram1876_run0 := by decide +kernel

private def box17503_13_gram1876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1876_run0.bind (run row17503Orientation.signs 7 0x215093a8a943438193a853a851a8))).map Grid.toRows)
private def box17503_13_gram1876_run8 : Option (Grid 11) := box17503_13_gram1876_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1876_run8_eq : (box17503_13_gram1876_run0.bind (run row17503Orientation.signs 7 0x215093a8a943438193a853a851a8)) = box17503_13_gram1876_run8 := by decide +kernel

private theorem box17503_13_gram1876_run : box17503_13_gram1870_right.bind (run row17503Orientation.signs 15 0x215093a8a943438193a853a851a850a884a1a381a0815081a94190318031) = box17503_13_gram1876_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x215093a8a943438193a853a851a850a884a1a381a0815081a94190318031 box17503_13_gram1876_run0_eq (box17503_13_gram1876_run8_eq)

private def box17503_13_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1876_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1876_left : Option (Grid 11) := box17503_13_gram1876_leftRows.map Grid.ofRows
private theorem box17503_13_gram1876_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1876_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1876_left := by decide +kernel

private def box17503_13_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1876_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1876_right : Option (Grid 11) := box17503_13_gram1876_rightRows.map Grid.ofRows
private theorem box17503_13_gram1876_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1876_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1876_right := by decide +kernel

private def box17503_13_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1876_left.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5a943954384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1877_run0 : Option (Grid 11) := box17503_13_gram1877_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run0_eq : (box17503_13_gram1876_left.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5a943954384a154a140a1a381a081a251)) = box17503_13_gram1877_run0 := by decide +kernel

private def box17503_13_gram1877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5))).map Grid.toRows)
private def box17503_13_gram1877_run8 : Option (Grid 11) := box17503_13_gram1877_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run8_eq : (box17503_13_gram1877_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5)) = box17503_13_gram1877_run8 := by decide +kernel

private def box17503_13_gram1877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a9439043))).map Grid.toRows)
private def box17503_13_gram1877_run16 : Option (Grid 11) := box17503_13_gram1877_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run16_eq : (box17503_13_gram1877_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a9439043)) = box17503_13_gram1877_run16 := by decide +kernel

private def box17503_13_gram1877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run16.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a84098))).map Grid.toRows)
private def box17503_13_gram1877_run24 : Option (Grid 11) := box17503_13_gram1877_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run24_eq : (box17503_13_gram1877_run16.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a84098)) = box17503_13_gram1877_run24 := by decide +kernel

private def box17503_13_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run24.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a1))).map Grid.toRows)
private def box17503_13_gram1877_run32 : Option (Grid 11) := box17503_13_gram1877_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run32_eq : (box17503_13_gram1877_run24.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a1)) = box17503_13_gram1877_run32 := by decide +kernel

private def box17503_13_gram1877_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run32.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0))).map Grid.toRows)
private def box17503_13_gram1877_run40 : Option (Grid 11) := box17503_13_gram1877_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run40_eq : (box17503_13_gram1877_run32.bind (run row17503Orientation.signs 8 0x843043104098905292a150a1a251a04121a0)) = box17503_13_gram1877_run40 := by decide +kernel

private def box17503_13_gram1877_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1877_run40.bind (run row17503Orientation.signs 1 0x8430))).map Grid.toRows)
private def box17503_13_gram1877_run48 : Option (Grid 11) := box17503_13_gram1877_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1877_run48_eq : (box17503_13_gram1877_run40.bind (run row17503Orientation.signs 1 0x8430)) = box17503_13_gram1877_run48 := by decide +kernel

private theorem box17503_13_gram1877_run : box17503_13_gram1876_left.bind (run row17503Orientation.signs 49 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5a943954384a154a140a1a381a081a251) = box17503_13_gram1877_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5a943954384a154a140a1a381a081a251 box17503_13_gram1877_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5 box17503_13_gram1877_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a9439043 box17503_13_gram1877_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a84098 box17503_13_gram1877_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a1 box17503_13_gram1877_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x843043104098905292a150a1a251a04121a0 box17503_13_gram1877_run40_eq (box17503_13_gram1877_run48_eq))))))

def box17503_13_gram1877 : Tree 11 := .close 49 0x843043104098905292a150a1a251a04121a0849095a8409891849183a943905250a140a14381a251a04121a0849093a8409892859052a251215095a89285a94390434381503195a893a853a851a850a882a5a943954384a154a140a1a381a081a251
private theorem box17503_13_gram1877_checked : box17503_13_gram1877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1876_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1877_run (by decide +kernel)

private def box17503_13_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1876_right.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a451a4a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1878_run0 : Option (Grid 11) := box17503_13_gram1878_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run0_eq : (box17503_13_gram1876_right.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a451a4a943954384a154a140a1a381a081)) = box17503_13_gram1878_run0 := by decide +kernel

private def box17503_13_gram1878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run0.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a4))).map Grid.toRows)
private def box17503_13_gram1878_run8 : Option (Grid 11) := box17503_13_gram1878_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run8_eq : (box17503_13_gram1878_run0.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a4)) = box17503_13_gram1878_run8 := by decide +kernel

private def box17503_13_gram1878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run8.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081))).map Grid.toRows)
private def box17503_13_gram1878_run16 : Option (Grid 11) := box17503_13_gram1878_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run16_eq : (box17503_13_gram1878_run8.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081)) = box17503_13_gram1878_run16 := by decide +kernel

private def box17503_13_gram1878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run16.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a4))).map Grid.toRows)
private def box17503_13_gram1878_run24 : Option (Grid 11) := box17503_13_gram1878_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run24_eq : (box17503_13_gram1878_run16.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a4)) = box17503_13_gram1878_run24 := by decide +kernel

private def box17503_13_gram1878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run24.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a1))).map Grid.toRows)
private def box17503_13_gram1878_run32 : Option (Grid 11) := box17503_13_gram1878_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run32_eq : (box17503_13_gram1878_run24.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a1)) = box17503_13_gram1878_run32 := by decide +kernel

private def box17503_13_gram1878_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run32.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a0415031849091809130))).map Grid.toRows)
private def box17503_13_gram1878_run40 : Option (Grid 11) := box17503_13_gram1878_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run40_eq : (box17503_13_gram1878_run32.bind (run row17503Orientation.signs 8 0x80944093905250a143819541a0415031849091809130)) = box17503_13_gram1878_run40 := by decide +kernel

private def box17503_13_gram1878_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1878_run40.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_13_gram1878_run48 : Option (Grid 11) := box17503_13_gram1878_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1878_run48_eq : (box17503_13_gram1878_run40.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_13_gram1878_run48 := by decide +kernel

private theorem box17503_13_gram1878_run : box17503_13_gram1876_right.bind (run row17503Orientation.signs 51 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a451a4a943954384a154a140a1a381a081) = box17503_13_gram1878_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a451a4a943954384a154a140a1a381a081 box17503_13_gram1878_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a4 box17503_13_gram1878_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081 box17503_13_gram1878_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a4 box17503_13_gram1878_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a1 box17503_13_gram1878_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905250a143819541a0415031849091809130 box17503_13_gram1878_run40_eq (box17503_13_gram1878_run48_eq))))))

def box17503_13_gram1878 : Tree 11 := .close 51 0x80944093905250a143819541a041503184909180913093a892a8409882a58295a943905254a192a143815081a2518490215095a851a49183a9439043905254a192a143815081a2515031215095a893a851a850a891a451a4a943954384a154a140a1a381a081
private theorem box17503_13_gram1878_checked : box17503_13_gram1878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1876_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1878_run (by decide +kernel)

def box17503_13_gram1876 : Tree 11 := .split 15 0x215093a8a943438193a853a851a850a884a1a381a0815081a94190318031 1 10 (144535717181143) box17503_13_gram1877 box17503_13_gram1878
private theorem box17503_13_gram1876_checked : box17503_13_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1870_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1876_run box17503_13_gram1876_left_eq box17503_13_gram1876_right_eq box17503_13_gram1877_checked box17503_13_gram1878_checked

def box17503_13_gram1870 : Tree 11 := .split 1 0x91a8 1 8 (188213684013902) box17503_13_gram1871 box17503_13_gram1876
private theorem box17503_13_gram1870_checked : box17503_13_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1858_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1870_run box17503_13_gram1870_left_eq box17503_13_gram1870_right_eq box17503_13_gram1871_checked box17503_13_gram1876_checked

def box17503_13_gram1858 : Tree 11 := .split 4 0x938191a451a49183 8 10 (-39324364909653) box17503_13_gram1859 box17503_13_gram1870
theorem box17503_13_gram1858_checked : box17503_13_gram1858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1832_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1858_run box17503_13_gram1858_left_eq box17503_13_gram1858_right_eq box17503_13_gram1859_checked box17503_13_gram1870_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

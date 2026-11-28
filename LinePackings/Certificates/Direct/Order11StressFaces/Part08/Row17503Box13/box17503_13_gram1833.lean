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
private theorem box17503_13_gram1833_run : box17503_13_gram1832_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1832_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1832_left

private def box17503_13_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1832_left 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1833_left : Option (Grid 11) := box17503_13_gram1833_leftRows.map Grid.ofRows
private theorem box17503_13_gram1833_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1832_left 0 0 8 10 (-39324364909653) false = box17503_13_gram1833_left := by decide +kernel

private def box17503_13_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1832_left 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1833_right : Option (Grid 11) := box17503_13_gram1833_rightRows.map Grid.ofRows
private theorem box17503_13_gram1833_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1832_left 0 0 8 10 (-39324364909653) true = box17503_13_gram1833_right := by decide +kernel

private def box17503_13_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1833_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_13_gram1834_run0 : Option (Grid 11) := box17503_13_gram1834_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1834_run0_eq : (box17503_13_gram1833_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_13_gram1834_run0 := by decide +kernel

private theorem box17503_13_gram1834_run : box17503_13_gram1833_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_13_gram1834_run0 :=
  box17503_13_gram1834_run0_eq

private def box17503_13_gram1834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1834_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1834_left : Option (Grid 11) := box17503_13_gram1834_leftRows.map Grid.ofRows
private theorem box17503_13_gram1834_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1834_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1834_left := by decide +kernel

private def box17503_13_gram1834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1834_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1834_right : Option (Grid 11) := box17503_13_gram1834_rightRows.map Grid.ofRows
private theorem box17503_13_gram1834_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1834_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1834_right := by decide +kernel

private def box17503_13_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1834_left.bind (run row17503Orientation.signs 5 0xa941918484a193818031))).map Grid.toRows)
private def box17503_13_gram1835_run0 : Option (Grid 11) := box17503_13_gram1835_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1835_run0_eq : (box17503_13_gram1834_left.bind (run row17503Orientation.signs 5 0xa941918484a193818031)) = box17503_13_gram1835_run0 := by decide +kernel

private theorem box17503_13_gram1835_run : box17503_13_gram1834_left.bind (run row17503Orientation.signs 5 0xa941918484a193818031) = box17503_13_gram1835_run0 :=
  box17503_13_gram1835_run0_eq

private def box17503_13_gram1835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1835_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1835_left : Option (Grid 11) := box17503_13_gram1835_leftRows.map Grid.ofRows
private theorem box17503_13_gram1835_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1835_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1835_left := by decide +kernel

private def box17503_13_gram1835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1835_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1835_right : Option (Grid 11) := box17503_13_gram1835_rightRows.map Grid.ofRows
private theorem box17503_13_gram1835_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1835_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1835_right := by decide +kernel

private def box17503_13_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1835_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a251215093a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1836_run0 : Option (Grid 11) := box17503_13_gram1836_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run0_eq : (box17503_13_gram1835_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a251215093a853a851a850a884a140a1a381a081)) = box17503_13_gram1836_run0 := by decide +kernel

private def box17503_13_gram1836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1836_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a2512150))).map Grid.toRows)
private def box17503_13_gram1836_run8 : Option (Grid 11) := box17503_13_gram1836_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run8_eq : (box17503_13_gram1836_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a2512150)) = box17503_13_gram1836_run8 := by decide +kernel

private def box17503_13_gram1836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1836_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8))).map Grid.toRows)
private def box17503_13_gram1836_run16 : Option (Grid 11) := box17503_13_gram1836_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run16_eq : (box17503_13_gram1836_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8)) = box17503_13_gram1836_run16 := by decide +kernel

private def box17503_13_gram1836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1836_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0))).map Grid.toRows)
private def box17503_13_gram1836_run24 : Option (Grid 11) := box17503_13_gram1836_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run24_eq : (box17503_13_gram1836_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0)) = box17503_13_gram1836_run24 := by decide +kernel

private def box17503_13_gram1836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1836_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943))).map Grid.toRows)
private def box17503_13_gram1836_run32 : Option (Grid 11) := box17503_13_gram1836_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run32_eq : (box17503_13_gram1836_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943)) = box17503_13_gram1836_run32 := by decide +kernel

private def box17503_13_gram1836_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1836_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980))).map Grid.toRows)
private def box17503_13_gram1836_run40 : Option (Grid 11) := box17503_13_gram1836_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1836_run40_eq : (box17503_13_gram1836_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980)) = box17503_13_gram1836_run40 := by decide +kernel

private theorem box17503_13_gram1836_run : box17503_13_gram1835_left.bind (run row17503Orientation.signs 48 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a251215093a853a851a850a884a140a1a381a081) = box17503_13_gram1836_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a251215093a853a851a850a884a140a1a381a081 box17503_13_gram1836_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a2512150 box17503_13_gram1836_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8 box17503_13_gram1836_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0 box17503_13_gram1836_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943 box17503_13_gram1836_run32_eq (box17503_13_gram1836_run40_eq)))))

def box17503_13_gram1836 : Tree 11 := .close 48 0x905292a190a150a1a941a04121a0a9809180913093a84098a28591849084a943905243818490409892859043905282a0a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a251215093a853a851a850a884a140a1a381a081
private theorem box17503_13_gram1836_checked : box17503_13_gram1836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1835_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1836_run (by decide +kernel)

private def box17503_13_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1835_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a25193a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1837_run0 : Option (Grid 11) := box17503_13_gram1837_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run0_eq : (box17503_13_gram1835_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a25193a853a851a850a884a140a1a381a081)) = box17503_13_gram1837_run0 := by decide +kernel

private def box17503_13_gram1837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a251))).map Grid.toRows)
private def box17503_13_gram1837_run8 : Option (Grid 11) := box17503_13_gram1837_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run8_eq : (box17503_13_gram1837_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a251)) = box17503_13_gram1837_run8 := by decide +kernel

private def box17503_13_gram1837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_13_gram1837_run16 : Option (Grid 11) := box17503_13_gram1837_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run16_eq : (box17503_13_gram1837_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943)) = box17503_13_gram1837_run16 := by decide +kernel

private def box17503_13_gram1837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8))).map Grid.toRows)
private def box17503_13_gram1837_run24 : Option (Grid 11) := box17503_13_gram1837_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run24_eq : (box17503_13_gram1837_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8)) = box17503_13_gram1837_run24 := by decide +kernel

private def box17503_13_gram1837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052))).map Grid.toRows)
private def box17503_13_gram1837_run32 : Option (Grid 11) := box17503_13_gram1837_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run32_eq : (box17503_13_gram1837_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052)) = box17503_13_gram1837_run32 := by decide +kernel

private def box17503_13_gram1837_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052))).map Grid.toRows)
private def box17503_13_gram1837_run40 : Option (Grid 11) := box17503_13_gram1837_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run40_eq : (box17503_13_gram1837_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052)) = box17503_13_gram1837_run40 := by decide +kernel

private def box17503_13_gram1837_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a1))).map Grid.toRows)
private def box17503_13_gram1837_run48 : Option (Grid 11) := box17503_13_gram1837_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run48_eq : (box17503_13_gram1837_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a1)) = box17503_13_gram1837_run48 := by decide +kernel

private def box17503_13_gram1837_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a08490))).map Grid.toRows)
private def box17503_13_gram1837_run56 : Option (Grid 11) := box17503_13_gram1837_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run56_eq : (box17503_13_gram1837_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a08490)) = box17503_13_gram1837_run56 := by decide +kernel

private def box17503_13_gram1837_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run56.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980))).map Grid.toRows)
private def box17503_13_gram1837_run64 : Option (Grid 11) := box17503_13_gram1837_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run64_eq : (box17503_13_gram1837_run56.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980)) = box17503_13_gram1837_run64 := by decide +kernel

private def box17503_13_gram1837_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1837_run64.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram1837_run72 : Option (Grid 11) := box17503_13_gram1837_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1837_run72_eq : (box17503_13_gram1837_run64.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram1837_run72 := by decide +kernel

private theorem box17503_13_gram1837_run : box17503_13_gram1835_right.bind (run row17503Orientation.signs 73 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a25193a853a851a850a884a140a1a381a081) = box17503_13_gram1837_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a25193a853a851a850a884a140a1a381a081 box17503_13_gram1837_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a251 box17503_13_gram1837_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943 box17503_13_gram1837_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8 box17503_13_gram1837_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052 box17503_13_gram1837_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052 box17503_13_gram1837_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a1 box17503_13_gram1837_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a08490 box17503_13_gram1837_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a941a04121a0a980 box17503_13_gram1837_run64_eq (box17503_13_gram1837_run72_eq)))))))))

def box17503_13_gram1837 : Tree 11 := .close 73 0x905292a190a150a1a251a941a04121a0a98091304098a28591849052a04182a0849095a893a850a84098a9439043905240a14381a041849095a840989285a9439052438182a0849095a8a2859285a9439052438182a08490a2859285905282a095a8a2859285a94382a095a893a8a285a943904382a093a8a943954354a14381a25193a853a851a850a884a140a1a381a081
private theorem box17503_13_gram1837_checked : box17503_13_gram1837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1835_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1837_run (by decide +kernel)

def box17503_13_gram1835 : Tree 11 := .split 5 0xa941918484a193818031 1 10 (132157911031555) box17503_13_gram1836 box17503_13_gram1837
private theorem box17503_13_gram1835_checked : box17503_13_gram1835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1834_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1835_run box17503_13_gram1835_left_eq box17503_13_gram1835_right_eq box17503_13_gram1836_checked box17503_13_gram1837_checked

private def box17503_13_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1834_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_13_gram1838_run0 : Option (Grid 11) := box17503_13_gram1838_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1838_run0_eq : (box17503_13_gram1834_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031)) = box17503_13_gram1838_run0 := by decide +kernel

private def box17503_13_gram1838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1838_run0.bind (run row17503Orientation.signs 3 0x954393a854a1))).map Grid.toRows)
private def box17503_13_gram1838_run8 : Option (Grid 11) := box17503_13_gram1838_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1838_run8_eq : (box17503_13_gram1838_run0.bind (run row17503Orientation.signs 3 0x954393a854a1)) = box17503_13_gram1838_run8 := by decide +kernel

private theorem box17503_13_gram1838_run : box17503_13_gram1834_right.bind (run row17503Orientation.signs 11 0x954393a854a14381a94153a891a851a884a1a3818031) = box17503_13_gram1838_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954393a854a14381a94153a891a851a884a1a3818031 box17503_13_gram1838_run0_eq (box17503_13_gram1838_run8_eq)

private def box17503_13_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1838_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1838_left : Option (Grid 11) := box17503_13_gram1838_leftRows.map Grid.ofRows
private theorem box17503_13_gram1838_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1838_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1838_left := by decide +kernel

private def box17503_13_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1838_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1838_right : Option (Grid 11) := box17503_13_gram1838_rightRows.map Grid.ofRows
private theorem box17503_13_gram1838_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1838_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1838_right := by decide +kernel

private def box17503_13_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1838_left.bind (run row17503Orientation.signs 8 0x918393a8a943438193a8a94384a1a381))).map Grid.toRows)
private def box17503_13_gram1839_run0 : Option (Grid 11) := box17503_13_gram1839_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1839_run0_eq : (box17503_13_gram1838_left.bind (run row17503Orientation.signs 8 0x918393a8a943438193a8a94384a1a381)) = box17503_13_gram1839_run0 := by decide +kernel

private theorem box17503_13_gram1839_run : box17503_13_gram1838_left.bind (run row17503Orientation.signs 8 0x918393a8a943438193a8a94384a1a381) = box17503_13_gram1839_run0 :=
  box17503_13_gram1839_run0_eq

private def box17503_13_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1839_run0 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1839_left : Option (Grid 11) := box17503_13_gram1839_leftRows.map Grid.ofRows
private theorem box17503_13_gram1839_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1839_run0 0 0 8 10 (-45513267984447) false = box17503_13_gram1839_left := by decide +kernel

private def box17503_13_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1839_run0 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1839_right : Option (Grid 11) := box17503_13_gram1839_rightRows.map Grid.ofRows
private theorem box17503_13_gram1839_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1839_run0 0 0 8 10 (-45513267984447) true = box17503_13_gram1839_right := by decide +kernel

private def box17503_13_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1839_left.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1840_run0 : Option (Grid 11) := box17503_13_gram1840_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run0_eq : (box17503_13_gram1839_left.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_13_gram1840_run0 := by decide +kernel

private def box17503_13_gram1840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1840_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1840_run8 : Option (Grid 11) := box17503_13_gram1840_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run8_eq : (box17503_13_gram1840_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a8)) = box17503_13_gram1840_run8 := by decide +kernel

private def box17503_13_gram1840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1840_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a1))).map Grid.toRows)
private def box17503_13_gram1840_run16 : Option (Grid 11) := box17503_13_gram1840_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run16_eq : (box17503_13_gram1840_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a1)) = box17503_13_gram1840_run16 := by decide +kernel

private def box17503_13_gram1840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1840_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a08490))).map Grid.toRows)
private def box17503_13_gram1840_run24 : Option (Grid 11) := box17503_13_gram1840_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run24_eq : (box17503_13_gram1840_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a08490)) = box17503_13_gram1840_run24 := by decide +kernel

private def box17503_13_gram1840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1840_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043))).map Grid.toRows)
private def box17503_13_gram1840_run32 : Option (Grid 11) := box17503_13_gram1840_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run32_eq : (box17503_13_gram1840_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a0a98091845043)) = box17503_13_gram1840_run32 := by decide +kernel

private def box17503_13_gram1840_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1840_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram1840_run40 : Option (Grid 11) := box17503_13_gram1840_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1840_run40_eq : (box17503_13_gram1840_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram1840_run40 := by decide +kernel

private theorem box17503_13_gram1840_run : box17503_13_gram1839_left.bind (run row17503Orientation.signs 41 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_13_gram1840_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081 box17503_13_gram1840_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a8 box17503_13_gram1840_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a1 box17503_13_gram1840_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a08490 box17503_13_gram1840_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a1a251a94121a0a98091845043 box17503_13_gram1840_run32_eq (box17503_13_gram1840_run40_eq)))))

def box17503_13_gram1840 : Tree 11 := .close 41 0x905292a190a1a251a94121a0a98091845043905292a150a14381a251a04121a084909180913095a84098a9439043905254a192a14381a2515031215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_13_gram1840_checked : box17503_13_gram1840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1839_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1840_run (by decide +kernel)

private def box17503_13_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1839_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1841_run0 : Option (Grid 11) := box17503_13_gram1841_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1841_run0_eq : (box17503_13_gram1839_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a851a850a89184a94384a140a1a381a081)) = box17503_13_gram1841_run0 := by decide +kernel

private def box17503_13_gram1841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1841_run0.bind (run row17503Orientation.signs 7 0xa8418490905292a1a251215095a8))).map Grid.toRows)
private def box17503_13_gram1841_run8 : Option (Grid 11) := box17503_13_gram1841_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1841_run8_eq : (box17503_13_gram1841_run0.bind (run row17503Orientation.signs 7 0xa8418490905292a1a251215095a8)) = box17503_13_gram1841_run8 := by decide +kernel

private theorem box17503_13_gram1841_run : box17503_13_gram1839_right.bind (run row17503Orientation.signs 15 0xa8418490905292a1a251215095a851a850a89184a94384a140a1a381a081) = box17503_13_gram1841_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa8418490905292a1a251215095a851a850a89184a94384a140a1a381a081 box17503_13_gram1841_run0_eq (box17503_13_gram1841_run8_eq)

def box17503_13_gram1841 : Tree 11 := .close 15 0xa8418490905292a1a251215095a851a850a89184a94384a140a1a381a081
private theorem box17503_13_gram1841_checked : box17503_13_gram1841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1839_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1841_run (by decide +kernel)

def box17503_13_gram1839 : Tree 11 := .split 8 0x918393a8a943438193a8a94384a1a381 8 10 (-45513267984447) box17503_13_gram1840 box17503_13_gram1841
private theorem box17503_13_gram1839_checked : box17503_13_gram1839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1838_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1839_run box17503_13_gram1839_left_eq box17503_13_gram1839_right_eq box17503_13_gram1840_checked box17503_13_gram1841_checked

private def box17503_13_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1838_right.bind (run row17503Orientation.signs 7 0x438193a891a451a4a94384a1a381))).map Grid.toRows)
private def box17503_13_gram1842_run0 : Option (Grid 11) := box17503_13_gram1842_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1842_run0_eq : (box17503_13_gram1838_right.bind (run row17503Orientation.signs 7 0x438193a891a451a4a94384a1a381)) = box17503_13_gram1842_run0 := by decide +kernel

private theorem box17503_13_gram1842_run : box17503_13_gram1838_right.bind (run row17503Orientation.signs 7 0x438193a891a451a4a94384a1a381) = box17503_13_gram1842_run0 :=
  box17503_13_gram1842_run0_eq

private def box17503_13_gram1842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1842_run0 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1842_left : Option (Grid 11) := box17503_13_gram1842_leftRows.map Grid.ofRows
private theorem box17503_13_gram1842_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1842_run0 0 0 8 10 (-45513267984447) false = box17503_13_gram1842_left := by decide +kernel

private def box17503_13_gram1842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1842_run0 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1842_right : Option (Grid 11) := box17503_13_gram1842_rightRows.map Grid.ofRows
private theorem box17503_13_gram1842_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1842_run0 0 0 8 10 (-45513267984447) true = box17503_13_gram1842_right := by decide +kernel

private def box17503_13_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1842_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1843_run0 : Option (Grid 11) := box17503_13_gram1843_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run0_eq : (box17503_13_gram1842_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_13_gram1843_run0 := by decide +kernel

private def box17503_13_gram1843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1843_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1843_run8 : Option (Grid 11) := box17503_13_gram1843_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run8_eq : (box17503_13_gram1843_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a8)) = box17503_13_gram1843_run8 := by decide +kernel

private def box17503_13_gram1843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1843_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a94390439052))).map Grid.toRows)
private def box17503_13_gram1843_run16 : Option (Grid 11) := box17503_13_gram1843_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run16_eq : (box17503_13_gram1843_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a94390439052)) = box17503_13_gram1843_run16 := by decide +kernel

private def box17503_13_gram1843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1843_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150))).map Grid.toRows)
private def box17503_13_gram1843_run24 : Option (Grid 11) := box17503_13_gram1843_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run24_eq : (box17503_13_gram1843_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150)) = box17503_13_gram1843_run24 := by decide +kernel

private def box17503_13_gram1843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1843_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098))).map Grid.toRows)
private def box17503_13_gram1843_run32 : Option (Grid 11) := box17503_13_gram1843_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run32_eq : (box17503_13_gram1843_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a041502121a09180431095a893a84098)) = box17503_13_gram1843_run32 := by decide +kernel

private def box17503_13_gram1843_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1843_run32.bind (run row17503Orientation.signs 6 0x80944093905292a150a1a251))).map Grid.toRows)
private def box17503_13_gram1843_run40 : Option (Grid 11) := box17503_13_gram1843_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1843_run40_eq : (box17503_13_gram1843_run32.bind (run row17503Orientation.signs 6 0x80944093905292a150a1a251)) = box17503_13_gram1843_run40 := by decide +kernel

private theorem box17503_13_gram1843_run : box17503_13_gram1842_left.bind (run row17503Orientation.signs 46 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_13_gram1843_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_13_gram1843_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a8 box17503_13_gram1843_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a94390439052 box17503_13_gram1843_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150 box17503_13_gram1843_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905292a150a1a251a041502121a09180431095a893a84098 box17503_13_gram1843_run32_eq (box17503_13_gram1843_run40_eq)))))

def box17503_13_gram1843 : Tree 11 := .close 46 0x80944093905292a150a1a251a041502121a09180431095a893a84098a285905292a1a251a941a04191802150913095a8509840988295a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1843_checked : box17503_13_gram1843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1842_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1843_run (by decide +kernel)

private def box17503_13_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1842_right.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1844_run0 : Option (Grid 11) := box17503_13_gram1844_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1844_run0_eq : (box17503_13_gram1842_right.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_13_gram1844_run0 := by decide +kernel

private def box17503_13_gram1844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1844_run0.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1844_run8 : Option (Grid 11) := box17503_13_gram1844_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1844_run8_eq : (box17503_13_gram1844_run0.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a8)) = box17503_13_gram1844_run8 := by decide +kernel

private def box17503_13_gram1844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1844_run8.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a0413290324043104210409890439052))).map Grid.toRows)
private def box17503_13_gram1844_run16 : Option (Grid 11) := box17503_13_gram1844_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1844_run16_eq : (box17503_13_gram1844_run8.bind (run row17503Orientation.signs 8 0x205442a3a293429350a1a341a0413290324043104210409890439052)) = box17503_13_gram1844_run16 := by decide +kernel

private def box17503_13_gram1844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1844_run16.bind (run row17503Orientation.signs 6 0x205442a3a293429350a1a341))).map Grid.toRows)
private def box17503_13_gram1844_run24 : Option (Grid 11) := box17503_13_gram1844_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1844_run24_eq : (box17503_13_gram1844_run16.bind (run row17503Orientation.signs 6 0x205442a3a293429350a1a341)) = box17503_13_gram1844_run24 := by decide +kernel

private theorem box17503_13_gram1844_run : box17503_13_gram1842_right.bind (run row17503Orientation.signs 30 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_13_gram1844_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_13_gram1844_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a8 box17503_13_gram1844_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x205442a3a293429350a1a341a0413290324043104210409890439052 box17503_13_gram1844_run16_eq (box17503_13_gram1844_run24_eq)))

def box17503_13_gram1844 : Tree 11 := .close 30 0x205442a3a293429350a1a341a041329032404310421040989043905254a192a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1844_checked : box17503_13_gram1844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1842_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1844_run (by decide +kernel)

def box17503_13_gram1842 : Tree 11 := .split 7 0x438193a891a451a4a94384a1a381 8 10 (-45513267984447) box17503_13_gram1843 box17503_13_gram1844
private theorem box17503_13_gram1842_checked : box17503_13_gram1842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1838_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1842_run box17503_13_gram1842_left_eq box17503_13_gram1842_right_eq box17503_13_gram1843_checked box17503_13_gram1844_checked

def box17503_13_gram1838 : Tree 11 := .split 11 0x954393a854a14381a94153a891a851a884a1a3818031 1 10 (132157911031555) box17503_13_gram1839 box17503_13_gram1842
private theorem box17503_13_gram1838_checked : box17503_13_gram1838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1834_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1838_run box17503_13_gram1838_left_eq box17503_13_gram1838_right_eq box17503_13_gram1839_checked box17503_13_gram1842_checked

def box17503_13_gram1834 : Tree 11 := .split 3 0x9031938191a8 1 8 (188213684013902) box17503_13_gram1835 box17503_13_gram1838
private theorem box17503_13_gram1834_checked : box17503_13_gram1834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1833_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1834_run box17503_13_gram1834_left_eq box17503_13_gram1834_right_eq box17503_13_gram1835_checked box17503_13_gram1838_checked

private theorem box17503_13_gram1845_run : box17503_13_gram1833_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1833_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1833_right

private def box17503_13_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1833_right 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1845_left : Option (Grid 11) := box17503_13_gram1845_leftRows.map Grid.ofRows
private theorem box17503_13_gram1845_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1833_right 0 0 1 8 (188213684013902) false = box17503_13_gram1845_left := by decide +kernel

private def box17503_13_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1833_right 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1845_right : Option (Grid 11) := box17503_13_gram1845_rightRows.map Grid.ofRows
private theorem box17503_13_gram1845_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1833_right 0 0 1 8 (188213684013902) true = box17503_13_gram1845_right := by decide +kernel

private def box17503_13_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1845_left.bind (run row17503Orientation.signs 5 0x93819031918393818031))).map Grid.toRows)
private def box17503_13_gram1846_run0 : Option (Grid 11) := box17503_13_gram1846_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1846_run0_eq : (box17503_13_gram1845_left.bind (run row17503Orientation.signs 5 0x93819031918393818031)) = box17503_13_gram1846_run0 := by decide +kernel

private theorem box17503_13_gram1846_run : box17503_13_gram1845_left.bind (run row17503Orientation.signs 5 0x93819031918393818031) = box17503_13_gram1846_run0 :=
  box17503_13_gram1846_run0_eq

private def box17503_13_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1846_run0 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1846_left : Option (Grid 11) := box17503_13_gram1846_leftRows.map Grid.ofRows
private theorem box17503_13_gram1846_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1846_run0 0 0 8 10 (-33135461834859) false = box17503_13_gram1846_left := by decide +kernel

private def box17503_13_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1846_run0 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1846_right : Option (Grid 11) := box17503_13_gram1846_rightRows.map Grid.ofRows
private theorem box17503_13_gram1846_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1846_run0 0 0 8 10 (-33135461834859) true = box17503_13_gram1846_right := by decide +kernel

private def box17503_13_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1846_left.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a853a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1847_run0 : Option (Grid 11) := box17503_13_gram1847_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run0_eq : (box17503_13_gram1846_left.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a853a851a850a89184918384a1a381a081)) = box17503_13_gram1847_run0 := by decide +kernel

private def box17503_13_gram1847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_run0.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a8))).map Grid.toRows)
private def box17503_13_gram1847_run8 : Option (Grid 11) := box17503_13_gram1847_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run8_eq : (box17503_13_gram1847_run0.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a8)) = box17503_13_gram1847_run8 := by decide +kernel

private def box17503_13_gram1847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_run8.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a2859183))).map Grid.toRows)
private def box17503_13_gram1847_run16 : Option (Grid 11) := box17503_13_gram1847_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run16_eq : (box17503_13_gram1847_run8.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a2859183)) = box17503_13_gram1847_run16 := by decide +kernel

private def box17503_13_gram1847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_run16.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_13_gram1847_run24 : Option (Grid 11) := box17503_13_gram1847_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run24_eq : (box17503_13_gram1847_run16.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285)) = box17503_13_gram1847_run24 := by decide +kernel

private def box17503_13_gram1847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_run24.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_13_gram1847_run32 : Option (Grid 11) := box17503_13_gram1847_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run32_eq : (box17503_13_gram1847_run24.bind (run row17503Orientation.signs 8 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8)) = box17503_13_gram1847_run32 := by decide +kernel

private def box17503_13_gram1847_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_run32.bind (run row17503Orientation.signs 6 0x91839052a2859285954382a0))).map Grid.toRows)
private def box17503_13_gram1847_run40 : Option (Grid 11) := box17503_13_gram1847_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1847_run40_eq : (box17503_13_gram1847_run32.bind (run row17503Orientation.signs 6 0x91839052a2859285954382a0)) = box17503_13_gram1847_run40 := by decide +kernel

private theorem box17503_13_gram1847_run : box17503_13_gram1846_left.bind (run row17503Orientation.signs 46 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a853a851a850a89184918384a1a381a081) = box17503_13_gram1847_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a853a851a850a89184918384a1a381a081 box17503_13_gram1847_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a8 box17503_13_gram1847_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a2859183 box17503_13_gram1847_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285 box17503_13_gram1847_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8 box17503_13_gram1847_run32_eq (box17503_13_gram1847_run40_eq)))))

private def box17503_13_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1847_run40 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1847_left : Option (Grid 11) := box17503_13_gram1847_leftRows.map Grid.ofRows
private theorem box17503_13_gram1847_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1847_run40 0 0 1 10 (132157911031555) false = box17503_13_gram1847_left := by decide +kernel

private def box17503_13_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1847_run40 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1847_right : Option (Grid 11) := box17503_13_gram1847_rightRows.map Grid.ofRows
private theorem box17503_13_gram1847_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1847_run40 0 0 1 10 (132157911031555) true = box17503_13_gram1847_right := by decide +kernel

private def box17503_13_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_left.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285954384a154a140a1a081a941a980))).map Grid.toRows)
private def box17503_13_gram1848_run0 : Option (Grid 11) := box17503_13_gram1848_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1848_run0_eq : (box17503_13_gram1847_left.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285954384a154a140a1a081a941a980)) = box17503_13_gram1848_run0 := by decide +kernel

private def box17503_13_gram1848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1848_run0.bind (run row17503Orientation.signs 5 0x84104098905295a850a8))).map Grid.toRows)
private def box17503_13_gram1848_run8 : Option (Grid 11) := box17503_13_gram1848_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1848_run8_eq : (box17503_13_gram1848_run0.bind (run row17503Orientation.signs 5 0x84104098905295a850a8)) = box17503_13_gram1848_run8 := by decide +kernel

private theorem box17503_13_gram1848_run : box17503_13_gram1847_left.bind (run row17503Orientation.signs 13 0x84104098905295a850a89285954384a154a140a1a081a941a980) = box17503_13_gram1848_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x84104098905295a850a89285954384a154a140a1a081a941a980 box17503_13_gram1848_run0_eq (box17503_13_gram1848_run8_eq)

def box17503_13_gram1848 : Tree 11 := .close 13 0x84104098905295a850a89285954384a154a140a1a081a941a980
private theorem box17503_13_gram1848_checked : box17503_13_gram1848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1847_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1848_run (by decide +kernel)

private def box17503_13_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1847_right.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285954384a154a140a1a081a94182a0a980))).map Grid.toRows)
private def box17503_13_gram1849_run0 : Option (Grid 11) := box17503_13_gram1849_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1849_run0_eq : (box17503_13_gram1847_right.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285954384a154a140a1a081a94182a0a980)) = box17503_13_gram1849_run0 := by decide +kernel

private def box17503_13_gram1849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1849_run0.bind (run row17503Orientation.signs 6 0x40988094905295a850a89285))).map Grid.toRows)
private def box17503_13_gram1849_run8 : Option (Grid 11) := box17503_13_gram1849_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1849_run8_eq : (box17503_13_gram1849_run0.bind (run row17503Orientation.signs 6 0x40988094905295a850a89285)) = box17503_13_gram1849_run8 := by decide +kernel

private theorem box17503_13_gram1849_run : box17503_13_gram1847_right.bind (run row17503Orientation.signs 14 0x40988094905295a850a89285954384a154a140a1a081a94182a0a980) = box17503_13_gram1849_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40988094905295a850a89285954384a154a140a1a081a94182a0a980 box17503_13_gram1849_run0_eq (box17503_13_gram1849_run8_eq)

def box17503_13_gram1849 : Tree 11 := .close 14 0x40988094905295a850a89285954384a154a140a1a081a94182a0a980
private theorem box17503_13_gram1849_checked : box17503_13_gram1849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1847_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1849_run (by decide +kernel)

def box17503_13_gram1847 : Tree 11 := .split 46 0x91839052a2859285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a28582a0a285918382a093a854a14381a251a941215095a853a851a850a89184918384a1a381a081 1 10 (132157911031555) box17503_13_gram1848 box17503_13_gram1849
private theorem box17503_13_gram1847_checked : box17503_13_gram1847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1846_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1847_run box17503_13_gram1847_left_eq box17503_13_gram1847_right_eq box17503_13_gram1848_checked box17503_13_gram1849_checked

private def box17503_13_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1846_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183215093a851a850a8a285918484a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1850_run0 : Option (Grid 11) := box17503_13_gram1850_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1850_run0_eq : (box17503_13_gram1846_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183215093a851a850a8a285918484a1a381a081a941)) = box17503_13_gram1850_run0 := by decide +kernel

private def box17503_13_gram1850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1850_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183215093a8))).map Grid.toRows)
private def box17503_13_gram1850_run8 : Option (Grid 11) := box17503_13_gram1850_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1850_run8_eq : (box17503_13_gram1850_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183215093a8)) = box17503_13_gram1850_run8 := by decide +kernel

private def box17503_13_gram1850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1850_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_13_gram1850_run16 : Option (Grid 11) := box17503_13_gram1850_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1850_run16_eq : (box17503_13_gram1850_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_13_gram1850_run16 := by decide +kernel

private theorem box17503_13_gram1850_run : box17503_13_gram1846_right.bind (run row17503Orientation.signs 19 0x93a8a941918393a8a941918393a8a9419183215093a851a850a8a285918484a1a381a081a941) = box17503_13_gram1850_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a941918393a8a941918393a8a9419183215093a851a850a8a285918484a1a381a081a941 box17503_13_gram1850_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a8a941918393a8a9419183215093a8 box17503_13_gram1850_run8_eq (box17503_13_gram1850_run16_eq))

private def box17503_13_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1850_run16 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1850_left : Option (Grid 11) := box17503_13_gram1850_leftRows.map Grid.ofRows
private theorem box17503_13_gram1850_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1850_run16 0 0 1 10 (132157911031555) false = box17503_13_gram1850_left := by decide +kernel

private def box17503_13_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1850_run16 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1850_right : Option (Grid 11) := box17503_13_gram1850_rightRows.map Grid.ofRows
private theorem box17503_13_gram1850_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1850_run16 0 0 1 10 (132157911031555) true = box17503_13_gram1850_right := by decide +kernel

private def box17503_13_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1850_left.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a8918487a3918384a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1851_run0 : Option (Grid 11) := box17503_13_gram1851_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1851_run0_eq : (box17503_13_gram1850_left.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a8918487a3918384a140a1a381a081a251a941)) = box17503_13_gram1851_run0 := by decide +kernel

private def box17503_13_gram1851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1851_run0.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a89184))).map Grid.toRows)
private def box17503_13_gram1851_run8 : Option (Grid 11) := box17503_13_gram1851_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1851_run8_eq : (box17503_13_gram1851_run0.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a89184)) = box17503_13_gram1851_run8 := by decide +kernel

private def box17503_13_gram1851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1851_run8.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0))).map Grid.toRows)
private def box17503_13_gram1851_run16 : Option (Grid 11) := box17503_13_gram1851_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1851_run16_eq : (box17503_13_gram1851_run8.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0)) = box17503_13_gram1851_run16 := by decide +kernel

private def box17503_13_gram1851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1851_run16.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a872969285))).map Grid.toRows)
private def box17503_13_gram1851_run24 : Option (Grid 11) := box17503_13_gram1851_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1851_run24_eq : (box17503_13_gram1851_run16.bind (run row17503Orientation.signs 8 0x80944093906293a890a89276928560727251a94182a097a872969285)) = box17503_13_gram1851_run24 := by decide +kernel

private def box17503_13_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1851_run24.bind (run row17503Orientation.signs 6 0x80944093906293a890a89276))).map Grid.toRows)
private def box17503_13_gram1851_run32 : Option (Grid 11) := box17503_13_gram1851_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1851_run32_eq : (box17503_13_gram1851_run24.bind (run row17503Orientation.signs 6 0x80944093906293a890a89276)) = box17503_13_gram1851_run32 := by decide +kernel

private theorem box17503_13_gram1851_run : box17503_13_gram1850_left.bind (run row17503Orientation.signs 38 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a8918487a3918384a140a1a381a081a251a941) = box17503_13_gram1851_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a8918487a3918384a140a1a381a081a251a941 box17503_13_gram1851_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a89184 box17503_13_gram1851_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0 box17503_13_gram1851_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093906293a890a89276928560727251a94182a097a872969285 box17503_13_gram1851_run24_eq (box17503_13_gram1851_run32_eq))))

def box17503_13_gram1851 : Tree 11 := .close 38 0x80944093906293a890a89276928560727251a94182a097a8729692859183954375a154a14381a251a94182a0215097a893a853a851a870a850a8918487a3918384a140a1a381a081a251a941
private theorem box17503_13_gram1851_checked : box17503_13_gram1851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1850_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1851_run (by decide +kernel)

private def box17503_13_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1850_right.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1852_run0 : Option (Grid 11) := box17503_13_gram1852_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1852_run0_eq : (box17503_13_gram1850_right.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a381a081)) = box17503_13_gram1852_run0 := by decide +kernel

private def box17503_13_gram1852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1852_run0.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a14381a251a94153a851a8))).map Grid.toRows)
private def box17503_13_gram1852_run8 : Option (Grid 11) := box17503_13_gram1852_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1852_run8_eq : (box17503_13_gram1852_run0.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a14381a251a94153a851a8)) = box17503_13_gram1852_run8 := by decide +kernel

private def box17503_13_gram1852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1852_run8.bind (run row17503Orientation.signs 3 0x8490905295a8))).map Grid.toRows)
private def box17503_13_gram1852_run16 : Option (Grid 11) := box17503_13_gram1852_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1852_run16_eq : (box17503_13_gram1852_run8.bind (run row17503Orientation.signs 3 0x8490905295a8)) = box17503_13_gram1852_run16 := by decide +kernel

private theorem box17503_13_gram1852_run : box17503_13_gram1850_right.bind (run row17503Orientation.signs 19 0x8490905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a381a081) = box17503_13_gram1852_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8490905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a381a081 box17503_13_gram1852_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8490905295a8954354a192a14381a251a94153a851a8 box17503_13_gram1852_run8_eq (box17503_13_gram1852_run16_eq))

def box17503_13_gram1852 : Tree 11 := .close 19 0x8490905295a8954354a192a14381a251a94153a851a890a850a89184918384a140a1a381a081
private theorem box17503_13_gram1852_checked : box17503_13_gram1852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1850_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1852_run (by decide +kernel)

def box17503_13_gram1850 : Tree 11 := .split 19 0x93a8a941918393a8a941918393a8a9419183215093a851a850a8a285918484a1a381a081a941 1 10 (132157911031555) box17503_13_gram1851 box17503_13_gram1852
private theorem box17503_13_gram1850_checked : box17503_13_gram1850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1846_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1850_run box17503_13_gram1850_left_eq box17503_13_gram1850_right_eq box17503_13_gram1851_checked box17503_13_gram1852_checked

def box17503_13_gram1846 : Tree 11 := .split 5 0x93819031918393818031 8 10 (-33135461834859) box17503_13_gram1847 box17503_13_gram1850
private theorem box17503_13_gram1846_checked : box17503_13_gram1846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1845_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1846_run box17503_13_gram1846_left_eq box17503_13_gram1846_right_eq box17503_13_gram1847_checked box17503_13_gram1850_checked

private def box17503_13_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1845_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938191a890a440a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1853_run0 : Option (Grid 11) := box17503_13_gram1853_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1853_run0_eq : (box17503_13_gram1845_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938191a890a440a1a381a0818031)) = box17503_13_gram1853_run0 := by decide +kernel

private def box17503_13_gram1853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1853_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_13_gram1853_run8 : Option (Grid 11) := box17503_13_gram1853_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1853_run8_eq : (box17503_13_gram1853_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941)) = box17503_13_gram1853_run8 := by decide +kernel

private theorem box17503_13_gram1853_run : box17503_13_gram1845_right.bind (run row17503Orientation.signs 14 0x918393a8a941918393a8a9419183938191a890a440a1a381a0818031) = box17503_13_gram1853_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a8a9419183938191a890a440a1a381a0818031 box17503_13_gram1853_run0_eq (box17503_13_gram1853_run8_eq)

private def box17503_13_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1853_run8 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1853_left : Option (Grid 11) := box17503_13_gram1853_leftRows.map Grid.ofRows
private theorem box17503_13_gram1853_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1853_run8 0 0 8 10 (-33135461834859) false = box17503_13_gram1853_left := by decide +kernel

private def box17503_13_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1853_run8 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1853_right : Option (Grid 11) := box17503_13_gram1853_rightRows.map Grid.ofRows
private theorem box17503_13_gram1853_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1853_run8 0 0 8 10 (-33135461834859) true = box17503_13_gram1853_right := by decide +kernel

private def box17503_13_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1853_left.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a890a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1854_run0 : Option (Grid 11) := box17503_13_gram1854_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run0_eq : (box17503_13_gram1853_left.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a890a850a8918484a140a1a381a081a941)) = box17503_13_gram1854_run0 := by decide +kernel

private def box17503_13_gram1854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1854_run0.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1854_run8 : Option (Grid 11) := box17503_13_gram1854_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run8_eq : (box17503_13_gram1854_run0.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a8)) = box17503_13_gram1854_run8 := by decide +kernel

private def box17503_13_gram1854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1854_run8.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943))).map Grid.toRows)
private def box17503_13_gram1854_run16 : Option (Grid 11) := box17503_13_gram1854_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run16_eq : (box17503_13_gram1854_run8.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943)) = box17503_13_gram1854_run16 := by decide +kernel

private def box17503_13_gram1854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1854_run16.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098))).map Grid.toRows)
private def box17503_13_gram1854_run24 : Option (Grid 11) := box17503_13_gram1854_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run24_eq : (box17503_13_gram1854_run16.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098)) = box17503_13_gram1854_run24 := by decide +kernel

private def box17503_13_gram1854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1854_run24.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a8))).map Grid.toRows)
private def box17503_13_gram1854_run32 : Option (Grid 11) := box17503_13_gram1854_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run32_eq : (box17503_13_gram1854_run24.bind (run row17503Orientation.signs 8 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a8)) = box17503_13_gram1854_run32 := by decide +kernel

private def box17503_13_gram1854_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1854_run32.bind (run row17503Orientation.signs 7 0xa84084304310a0984098a9439052))).map Grid.toRows)
private def box17503_13_gram1854_run40 : Option (Grid 11) := box17503_13_gram1854_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1854_run40_eq : (box17503_13_gram1854_run32.bind (run row17503Orientation.signs 7 0xa84084304310a0984098a9439052)) = box17503_13_gram1854_run40 := by decide +kernel

private theorem box17503_13_gram1854_run : box17503_13_gram1853_left.bind (run row17503Orientation.signs 47 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a890a850a8918484a140a1a381a081a941) = box17503_13_gram1854_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a890a850a8918484a140a1a381a081a941 box17503_13_gram1854_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a8 box17503_13_gram1854_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943 box17503_13_gram1854_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098 box17503_13_gram1854_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a8 box17503_13_gram1854_run32_eq (box17503_13_gram1854_run40_eq)))))

def box17503_13_gram1854 : Tree 11 := .close 47 0xa84084304310a0984098a943905292a14381a2518490a380215095a850a89184a94340a14381a041849093a84098905295a89285a94195a882a59183a943954354a14381a251215093a853a851a890a850a8918484a140a1a381a081a941
private theorem box17503_13_gram1854_checked : box17503_13_gram1854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1853_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1854_run (by decide +kernel)

private def box17503_13_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1853_right.bind (run row17503Orientation.signs 8 0x93a8a94191a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_13_gram1855_run0 : Option (Grid 11) := box17503_13_gram1855_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1855_run0_eq : (box17503_13_gram1853_right.bind (run row17503Orientation.signs 8 0x93a8a94191a89183a94193a891a8a941)) = box17503_13_gram1855_run0 := by decide +kernel

private theorem box17503_13_gram1855_run : box17503_13_gram1853_right.bind (run row17503Orientation.signs 8 0x93a8a94191a89183a94193a891a8a941) = box17503_13_gram1855_run0 :=
  box17503_13_gram1855_run0_eq

private def box17503_13_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1855_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1855_left : Option (Grid 11) := box17503_13_gram1855_leftRows.map Grid.ofRows
private theorem box17503_13_gram1855_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1855_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1855_left := by decide +kernel

private def box17503_13_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1855_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1855_right : Option (Grid 11) := box17503_13_gram1855_rightRows.map Grid.ofRows
private theorem box17503_13_gram1855_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1855_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1855_right := by decide +kernel

private def box17503_13_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1855_left.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a94153a851a850a89184918384a140a1a081))).map Grid.toRows)
private def box17503_13_gram1856_run0 : Option (Grid 11) := box17503_13_gram1856_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1856_run0_eq : (box17503_13_gram1855_left.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a94153a851a850a89184918384a140a1a081)) = box17503_13_gram1856_run0 := by decide +kernel

private def box17503_13_gram1856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1856_run0.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a941))).map Grid.toRows)
private def box17503_13_gram1856_run8 : Option (Grid 11) := box17503_13_gram1856_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1856_run8_eq : (box17503_13_gram1856_run0.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a941)) = box17503_13_gram1856_run8 := by decide +kernel

private def box17503_13_gram1856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1856_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_13_gram1856_run16 : Option (Grid 11) := box17503_13_gram1856_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1856_run16_eq : (box17503_13_gram1856_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_13_gram1856_run16 := by decide +kernel

private theorem box17503_13_gram1856_run : box17503_13_gram1855_left.bind (run row17503Orientation.signs 17 0x4098905295a8954354a192a14381a251a94153a851a850a89184918384a140a1a081) = box17503_13_gram1856_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4098905295a8954354a192a14381a251a94153a851a850a89184918384a140a1a081 box17503_13_gram1856_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905295a8954354a192a14381a251a941 box17503_13_gram1856_run8_eq (box17503_13_gram1856_run16_eq))

def box17503_13_gram1856 : Tree 11 := .close 17 0x4098905295a8954354a192a14381a251a94153a851a850a89184918384a140a1a081
private theorem box17503_13_gram1856_checked : box17503_13_gram1856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1855_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1856_run (by decide +kernel)

private def box17503_13_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1855_right.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_13_gram1857_run0 : Option (Grid 11) := box17503_13_gram1857_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1857_run0_eq : (box17503_13_gram1855_right.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a081)) = box17503_13_gram1857_run0 := by decide +kernel

private def box17503_13_gram1857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1857_run0.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251))).map Grid.toRows)
private def box17503_13_gram1857_run8 : Option (Grid 11) := box17503_13_gram1857_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1857_run8_eq : (box17503_13_gram1857_run0.bind (run row17503Orientation.signs 8 0x4098905295a8954354a192a14381a251)) = box17503_13_gram1857_run8 := by decide +kernel

private theorem box17503_13_gram1857_run : box17503_13_gram1855_right.bind (run row17503Orientation.signs 16 0x4098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a081) = box17503_13_gram1857_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a081 box17503_13_gram1857_run0_eq (box17503_13_gram1857_run8_eq)

def box17503_13_gram1857 : Tree 11 := .close 16 0x4098905295a8954354a192a14381a251a94153a851a850a8918484a140a1a081
private theorem box17503_13_gram1857_checked : box17503_13_gram1857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1855_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1857_run (by decide +kernel)

def box17503_13_gram1855 : Tree 11 := .split 8 0x93a8a94191a89183a94193a891a8a941 1 10 (132157911031555) box17503_13_gram1856 box17503_13_gram1857
private theorem box17503_13_gram1855_checked : box17503_13_gram1855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1853_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1855_run box17503_13_gram1855_left_eq box17503_13_gram1855_right_eq box17503_13_gram1856_checked box17503_13_gram1857_checked

def box17503_13_gram1853 : Tree 11 := .split 14 0x918393a8a941918393a8a9419183938191a890a440a1a381a0818031 8 10 (-33135461834859) box17503_13_gram1854 box17503_13_gram1855
private theorem box17503_13_gram1853_checked : box17503_13_gram1853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1845_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1853_run box17503_13_gram1853_left_eq box17503_13_gram1853_right_eq box17503_13_gram1854_checked box17503_13_gram1855_checked

def box17503_13_gram1845 : Tree 11 := .split 0 0x0 1 8 (188213684013902) box17503_13_gram1846 box17503_13_gram1853
private theorem box17503_13_gram1845_checked : box17503_13_gram1845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1833_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1845_run box17503_13_gram1845_left_eq box17503_13_gram1845_right_eq box17503_13_gram1846_checked box17503_13_gram1853_checked

def box17503_13_gram1833 : Tree 11 := .split 0 0x0 8 10 (-39324364909653) box17503_13_gram1834 box17503_13_gram1845
theorem box17503_13_gram1833_checked : box17503_13_gram1833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1832_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1833_run box17503_13_gram1833_left_eq box17503_13_gram1833_right_eq box17503_13_gram1834_checked box17503_13_gram1845_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

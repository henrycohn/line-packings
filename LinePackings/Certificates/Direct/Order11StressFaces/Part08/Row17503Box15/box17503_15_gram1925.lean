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
private def box17503_15_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1903_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_15_gram1925_run0 : Option (Grid 11) := box17503_15_gram1925_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1925_run0_eq : (box17503_15_gram1903_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_15_gram1925_run0 := by decide +kernel

private theorem box17503_15_gram1925_run : box17503_15_gram1903_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_15_gram1925_run0 :=
  box17503_15_gram1925_run0_eq

private def box17503_15_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1925_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1925_left : Option (Grid 11) := box17503_15_gram1925_leftRows.map Grid.ofRows
private theorem box17503_15_gram1925_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1925_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1925_left := by decide +kernel

private def box17503_15_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1925_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1925_right : Option (Grid 11) := box17503_15_gram1925_rightRows.map Grid.ofRows
private theorem box17503_15_gram1925_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1925_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1925_right := by decide +kernel

private def box17503_15_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1925_left.bind (run row17503Orientation.signs 8 0xa943954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_15_gram1926_run0 : Option (Grid 11) := box17503_15_gram1926_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1926_run0_eq : (box17503_15_gram1925_left.bind (run row17503Orientation.signs 8 0xa943954354a1438153a851a884a1a38193818031)) = box17503_15_gram1926_run0 := by decide +kernel

private def box17503_15_gram1926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1926_run0.bind (run row17503Orientation.signs 2 0xa9439543))).map Grid.toRows)
private def box17503_15_gram1926_run8 : Option (Grid 11) := box17503_15_gram1926_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1926_run8_eq : (box17503_15_gram1926_run0.bind (run row17503Orientation.signs 2 0xa9439543)) = box17503_15_gram1926_run8 := by decide +kernel

private theorem box17503_15_gram1926_run : box17503_15_gram1925_left.bind (run row17503Orientation.signs 10 0xa943954354a1438153a851a884a1a38193818031) = box17503_15_gram1926_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa943954354a1438153a851a884a1a38193818031 box17503_15_gram1926_run0_eq (box17503_15_gram1926_run8_eq)

private def box17503_15_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1926_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1926_left : Option (Grid 11) := box17503_15_gram1926_leftRows.map Grid.ofRows
private theorem box17503_15_gram1926_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1926_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1926_left := by decide +kernel

private def box17503_15_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1926_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1926_right : Option (Grid 11) := box17503_15_gram1926_rightRows.map Grid.ofRows
private theorem box17503_15_gram1926_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1926_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1926_right := by decide +kernel

private def box17503_15_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1926_left.bind (run row17503Orientation.signs 8 0x93a8a943438193a884a190a1a381a081))).map Grid.toRows)
private def box17503_15_gram1927_run0 : Option (Grid 11) := box17503_15_gram1927_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1927_run0_eq : (box17503_15_gram1926_left.bind (run row17503Orientation.signs 8 0x93a8a943438193a884a190a1a381a081)) = box17503_15_gram1927_run0 := by decide +kernel

private theorem box17503_15_gram1927_run : box17503_15_gram1926_left.bind (run row17503Orientation.signs 8 0x93a8a943438193a884a190a1a381a081) = box17503_15_gram1927_run0 :=
  box17503_15_gram1927_run0_eq

private def box17503_15_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1927_run0 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1927_left : Option (Grid 11) := box17503_15_gram1927_leftRows.map Grid.ofRows
private theorem box17503_15_gram1927_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1927_run0 0 0 8 10 (-59891209889708) false = box17503_15_gram1927_left := by decide +kernel

private def box17503_15_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1927_run0 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1927_right : Option (Grid 11) := box17503_15_gram1927_rightRows.map Grid.ofRows
private theorem box17503_15_gram1927_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1927_run0 0 0 8 10 (-59891209889708) true = box17503_15_gram1927_right := by decide +kernel

private def box17503_15_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1927_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1928_run0 : Option (Grid 11) := box17503_15_gram1928_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run0_eq : (box17503_15_gram1927_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram1928_run0 := by decide +kernel

private def box17503_15_gram1928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram1928_run8 : Option (Grid 11) := box17503_15_gram1928_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run8_eq : (box17503_15_gram1928_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a8)) = box17503_15_gram1928_run8 := by decide +kernel

private def box17503_15_gram1928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a1))).map Grid.toRows)
private def box17503_15_gram1928_run16 : Option (Grid 11) := box17503_15_gram1928_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run16_eq : (box17503_15_gram1928_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a1)) = box17503_15_gram1928_run16 := by decide +kernel

private def box17503_15_gram1928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1))).map Grid.toRows)
private def box17503_15_gram1928_run24 : Option (Grid 11) := box17503_15_gram1928_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run24_eq : (box17503_15_gram1928_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1)) = box17503_15_gram1928_run24 := by decide +kernel

private def box17503_15_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a041))).map Grid.toRows)
private def box17503_15_gram1928_run32 : Option (Grid 11) := box17503_15_gram1928_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run32_eq : (box17503_15_gram1928_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a041)) = box17503_15_gram1928_run32 := by decide +kernel

private def box17503_15_gram1928_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1928_run40 : Option (Grid 11) := box17503_15_gram1928_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run40_eq : (box17503_15_gram1928_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94121a08490918093a850a8a2859184)) = box17503_15_gram1928_run40 := by decide +kernel

private def box17503_15_gram1928_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1928_run40.bind (run row17503Orientation.signs 6 0x80944093905292a14381a251))).map Grid.toRows)
private def box17503_15_gram1928_run48 : Option (Grid 11) := box17503_15_gram1928_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1928_run48_eq : (box17503_15_gram1928_run40.bind (run row17503Orientation.signs 6 0x80944093905292a14381a251)) = box17503_15_gram1928_run48 := by decide +kernel

private theorem box17503_15_gram1928_run : box17503_15_gram1927_left.bind (run row17503Orientation.signs 54 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram1928_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_15_gram1928_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a8 box17503_15_gram1928_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a1 box17503_15_gram1928_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1 box17503_15_gram1928_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a041 box17503_15_gram1928_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905292a14381a251a94121a08490918093a850a8a2859184 box17503_15_gram1928_run40_eq (box17503_15_gram1928_run48_eq))))))

def box17503_15_gram1928 : Tree 11 := .close 54 0x80944093905292a14381a251a94121a08490918093a850a8a28591845043905292a140a14381a251a941a04121a08490918040988295a285905292a1a25121a095a88295a9439043504354a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram1928_checked : box17503_15_gram1928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1927_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1928_run (by decide +kernel)

private def box17503_15_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1927_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1929_run0 : Option (Grid 11) := box17503_15_gram1929_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1929_run0_eq : (box17503_15_gram1927_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_15_gram1929_run0 := by decide +kernel

private def box17503_15_gram1929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1929_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram1929_run8 : Option (Grid 11) := box17503_15_gram1929_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1929_run8_eq : (box17503_15_gram1929_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a8)) = box17503_15_gram1929_run8 := by decide +kernel

private def box17503_15_gram1929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1929_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098))).map Grid.toRows)
private def box17503_15_gram1929_run16 : Option (Grid 11) := box17503_15_gram1929_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1929_run16_eq : (box17503_15_gram1929_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098)) = box17503_15_gram1929_run16 := by decide +kernel

private def box17503_15_gram1929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1929_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184))).map Grid.toRows)
private def box17503_15_gram1929_run24 : Option (Grid 11) := box17503_15_gram1929_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1929_run24_eq : (box17503_15_gram1929_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a94121a091309184)) = box17503_15_gram1929_run24 := by decide +kernel

private def box17503_15_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1929_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram1929_run32 : Option (Grid 11) := box17503_15_gram1929_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1929_run32_eq : (box17503_15_gram1929_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram1929_run32 := by decide +kernel

private theorem box17503_15_gram1929_run : box17503_15_gram1927_right.bind (run row17503Orientation.signs 33 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_15_gram1929_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a851a850a89184a94384a140a1a381a081 box17503_15_gram1929_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a8 box17503_15_gram1929_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098 box17503_15_gram1929_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a94121a091309184 box17503_15_gram1929_run24_eq (box17503_15_gram1929_run32_eq))))

def box17503_15_gram1929 : Tree 11 := .close 33 0x905292a190a150a1a251a94121a091309184908450434381a251a04121a084904098905254a192a1a251215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram1929_checked : box17503_15_gram1929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1927_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1929_run (by decide +kernel)

def box17503_15_gram1927 : Tree 11 := .split 8 0x93a8a943438193a884a190a1a381a081 8 10 (-59891209889708) box17503_15_gram1928 box17503_15_gram1929
private theorem box17503_15_gram1927_checked : box17503_15_gram1927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1926_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1927_run box17503_15_gram1927_left_eq box17503_15_gram1927_right_eq box17503_15_gram1928_checked box17503_15_gram1929_checked

private def box17503_15_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1926_right.bind (run row17503Orientation.signs 8 0x93a8a94390a1438193a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1930_run0 : Option (Grid 11) := box17503_15_gram1930_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1930_run0_eq : (box17503_15_gram1926_right.bind (run row17503Orientation.signs 8 0x93a8a94390a1438193a891a4a94384a1a381a081)) = box17503_15_gram1930_run0 := by decide +kernel

private def box17503_15_gram1930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1930_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_15_gram1930_run8 : Option (Grid 11) := box17503_15_gram1930_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1930_run8_eq : (box17503_15_gram1930_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_15_gram1930_run8 := by decide +kernel

private theorem box17503_15_gram1930_run : box17503_15_gram1926_right.bind (run row17503Orientation.signs 10 0x93a8a94390a1438193a891a4a94384a1a381a081) = box17503_15_gram1930_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a94390a1438193a891a4a94384a1a381a081 box17503_15_gram1930_run0_eq (box17503_15_gram1930_run8_eq)

private def box17503_15_gram1930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1930_run8 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1930_left : Option (Grid 11) := box17503_15_gram1930_leftRows.map Grid.ofRows
private theorem box17503_15_gram1930_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1930_run8 0 0 8 10 (-59891209889708) false = box17503_15_gram1930_left := by decide +kernel

private def box17503_15_gram1930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1930_run8 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1930_right : Option (Grid 11) := box17503_15_gram1930_rightRows.map Grid.ofRows
private theorem box17503_15_gram1930_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1930_run8 0 0 8 10 (-59891209889708) true = box17503_15_gram1930_right := by decide +kernel

private def box17503_15_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1930_left.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1931_run0 : Option (Grid 11) := box17503_15_gram1931_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run0_eq : (box17503_15_gram1930_left.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_15_gram1931_run0 := by decide +kernel

private def box17503_15_gram1931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram1931_run8 : Option (Grid 11) := box17503_15_gram1931_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run8_eq : (box17503_15_gram1931_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a8)) = box17503_15_gram1931_run8 := by decide +kernel

private def box17503_15_gram1931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a9435043))).map Grid.toRows)
private def box17503_15_gram1931_run16 : Option (Grid 11) := box17503_15_gram1931_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run16_eq : (box17503_15_gram1931_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a9435043)) = box17503_15_gram1931_run16 := by decide +kernel

private def box17503_15_gram1931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043))).map Grid.toRows)
private def box17503_15_gram1931_run24 : Option (Grid 11) := box17503_15_gram1931_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run24_eq : (box17503_15_gram1931_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043)) = box17503_15_gram1931_run24 := by decide +kernel

private def box17503_15_gram1931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1))).map Grid.toRows)
private def box17503_15_gram1931_run32 : Option (Grid 11) := box17503_15_gram1931_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run32_eq : (box17503_15_gram1931_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1)) = box17503_15_gram1931_run32 := by decide +kernel

private def box17503_15_gram1931_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a0849091805098))).map Grid.toRows)
private def box17503_15_gram1931_run40 : Option (Grid 11) := box17503_15_gram1931_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run40_eq : (box17503_15_gram1931_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a0849091805098)) = box17503_15_gram1931_run40 := by decide +kernel

private def box17503_15_gram1931_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run40.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a285))).map Grid.toRows)
private def box17503_15_gram1931_run48 : Option (Grid 11) := box17503_15_gram1931_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run48_eq : (box17503_15_gram1931_run40.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490321093a832a84298a285)) = box17503_15_gram1931_run48 := by decide +kernel

private def box17503_15_gram1931_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1931_run48.bind (run row17503Orientation.signs 6 0x312032542154429392a14381))).map Grid.toRows)
private def box17503_15_gram1931_run56 : Option (Grid 11) := box17503_15_gram1931_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1931_run56_eq : (box17503_15_gram1931_run48.bind (run row17503Orientation.signs 6 0x312032542154429392a14381)) = box17503_15_gram1931_run56 := by decide +kernel

private theorem box17503_15_gram1931_run : box17503_15_gram1930_left.bind (run row17503Orientation.signs 62 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_15_gram1931_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_15_gram1931_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a8 box17503_15_gram1931_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a9435043 box17503_15_gram1931_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043 box17503_15_gram1931_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1 box17503_15_gram1931_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a0849091805098 box17503_15_gram1931_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x312032542154429392a14381a25121a08490321093a832a84298a285 box17503_15_gram1931_run48_eq (box17503_15_gram1931_run56_eq)))))))

def box17503_15_gram1931 : Tree 11 := .close 62 0x312032542154429392a14381a25121a08490321093a832a84298a2859052a941a04182a021a08490918050984098a2859052509882959285905292a1a25182a021a0918095a8a285a9439043905292a1a25121a093a88295a943504354a192a14381a251215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram1931_checked : box17503_15_gram1931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1930_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1931_run (by decide +kernel)

private def box17503_15_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1930_right.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1932_run0 : Option (Grid 11) := box17503_15_gram1932_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run0_eq : (box17503_15_gram1930_right.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram1932_run0 := by decide +kernel

private def box17503_15_gram1932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run0.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram1932_run8 : Option (Grid 11) := box17503_15_gram1932_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run8_eq : (box17503_15_gram1932_run0.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a8)) = box17503_15_gram1932_run8 := by decide +kernel

private def box17503_15_gram1932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run8.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a1))).map Grid.toRows)
private def box17503_15_gram1932_run16 : Option (Grid 11) := box17503_15_gram1932_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run16_eq : (box17503_15_gram1932_run8.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a1)) = box17503_15_gram1932_run16 := by decide +kernel

private def box17503_15_gram1932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run16.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a8))).map Grid.toRows)
private def box17503_15_gram1932_run24 : Option (Grid 11) := box17503_15_gram1932_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run24_eq : (box17503_15_gram1932_run16.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a8)) = box17503_15_gram1932_run24 := by decide +kernel

private def box17503_15_gram1932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run24.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381))).map Grid.toRows)
private def box17503_15_gram1932_run32 : Option (Grid 11) := box17503_15_gram1932_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run32_eq : (box17503_15_gram1932_run24.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381)) = box17503_15_gram1932_run32 := by decide +kernel

private def box17503_15_gram1932_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run32.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098))).map Grid.toRows)
private def box17503_15_gram1932_run40 : Option (Grid 11) := box17503_15_gram1932_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run40_eq : (box17503_15_gram1932_run32.bind (run row17503Orientation.signs 8 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098)) = box17503_15_gram1932_run40 := by decide +kernel

private def box17503_15_gram1932_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1932_run40.bind (run row17503Orientation.signs 7 0x841040988094905292a150a140a1))).map Grid.toRows)
private def box17503_15_gram1932_run48 : Option (Grid 11) := box17503_15_gram1932_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1932_run48_eq : (box17503_15_gram1932_run40.bind (run row17503Orientation.signs 7 0x841040988094905292a150a140a1)) = box17503_15_gram1932_run48 := by decide +kernel

private theorem box17503_15_gram1932_run : box17503_15_gram1930_right.bind (run row17503Orientation.signs 55 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram1932_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_15_gram1932_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a8 box17503_15_gram1932_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a1 box17503_15_gram1932_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a8 box17503_15_gram1932_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381 box17503_15_gram1932_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098 box17503_15_gram1932_run40_eq (box17503_15_gram1932_run48_eq))))))

def box17503_15_gram1932 : Tree 11 := .close 55 0x841040988094905292a150a140a1a251a941a04121a0918095a8a0984098a2859184a9435043905292a140a14381a251a941a04121a08490918095a893a840988295a94390435043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram1932_checked : box17503_15_gram1932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1930_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1932_run (by decide +kernel)

def box17503_15_gram1930 : Tree 11 := .split 10 0x93a8a94390a1438193a891a4a94384a1a381a081 8 10 (-59891209889708) box17503_15_gram1931 box17503_15_gram1932
private theorem box17503_15_gram1930_checked : box17503_15_gram1930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1926_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1930_run box17503_15_gram1930_left_eq box17503_15_gram1930_right_eq box17503_15_gram1931_checked box17503_15_gram1932_checked

def box17503_15_gram1926 : Tree 11 := .split 10 0xa943954354a1438153a851a884a1a38193818031 1 10 (133563052548788) box17503_15_gram1927 box17503_15_gram1930
private theorem box17503_15_gram1926_checked : box17503_15_gram1926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1925_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1926_run box17503_15_gram1926_left_eq box17503_15_gram1926_right_eq box17503_15_gram1927_checked box17503_15_gram1930_checked

private def box17503_15_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1925_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a8a38143818031))).map Grid.toRows)
private def box17503_15_gram1933_run0 : Option (Grid 11) := box17503_15_gram1933_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1933_run0_eq : (box17503_15_gram1925_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a8a38143818031)) = box17503_15_gram1933_run0 := by decide +kernel

private def box17503_15_gram1933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1933_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_15_gram1933_run8 : Option (Grid 11) := box17503_15_gram1933_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1933_run8_eq : (box17503_15_gram1933_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_15_gram1933_run8 := by decide +kernel

private theorem box17503_15_gram1933_run : box17503_15_gram1925_right.bind (run row17503Orientation.signs 9 0x954354a1938153a891a851a8a38143818031) = box17503_15_gram1933_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1938153a891a851a8a38143818031 box17503_15_gram1933_run0_eq (box17503_15_gram1933_run8_eq)

private def box17503_15_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1933_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1933_left : Option (Grid 11) := box17503_15_gram1933_leftRows.map Grid.ofRows
private theorem box17503_15_gram1933_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1933_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1933_left := by decide +kernel

private def box17503_15_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1933_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1933_right : Option (Grid 11) := box17503_15_gram1933_rightRows.map Grid.ofRows
private theorem box17503_15_gram1933_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1933_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1933_right := by decide +kernel

private theorem box17503_15_gram1934_run : box17503_15_gram1933_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1933_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1933_left

private def box17503_15_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1933_left 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1934_left : Option (Grid 11) := box17503_15_gram1934_leftRows.map Grid.ofRows
private theorem box17503_15_gram1934_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1933_left 0 0 8 10 (-59891209889708) false = box17503_15_gram1934_left := by decide +kernel

private def box17503_15_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1933_left 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1934_right : Option (Grid 11) := box17503_15_gram1934_rightRows.map Grid.ofRows
private theorem box17503_15_gram1934_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1933_left 0 0 8 10 (-59891209889708) true = box17503_15_gram1934_right := by decide +kernel

private def box17503_15_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1934_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1a251a94153a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1935_run0 : Option (Grid 11) := box17503_15_gram1935_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1935_run0_eq : (box17503_15_gram1934_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1a251a94153a891a851a884a1a381a081)) = box17503_15_gram1935_run0 := by decide +kernel

private def box17503_15_gram1935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1935_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1))).map Grid.toRows)
private def box17503_15_gram1935_run8 : Option (Grid 11) := box17503_15_gram1935_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1935_run8_eq : (box17503_15_gram1935_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1)) = box17503_15_gram1935_run8 := by decide +kernel

private def box17503_15_gram1935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1935_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943))).map Grid.toRows)
private def box17503_15_gram1935_run16 : Option (Grid 11) := box17503_15_gram1935_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1935_run16_eq : (box17503_15_gram1935_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a25121a095a893a8a943)) = box17503_15_gram1935_run16 := by decide +kernel

private def box17503_15_gram1935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1935_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1935_run24 : Option (Grid 11) := box17503_15_gram1935_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1935_run24_eq : (box17503_15_gram1935_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1935_run24 := by decide +kernel

private theorem box17503_15_gram1935_run : box17503_15_gram1934_left.bind (run row17503Orientation.signs 25 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1a251a94153a891a851a884a1a381a081) = box17503_15_gram1935_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1a251a94153a891a851a884a1a381a081 box17503_15_gram1935_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1 box17503_15_gram1935_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa285a25121a08295a25121a095a893a8a943 box17503_15_gram1935_run16_eq (box17503_15_gram1935_run24_eq)))

private def box17503_15_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1935_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1935_left : Option (Grid 11) := box17503_15_gram1935_leftRows.map Grid.ofRows
private theorem box17503_15_gram1935_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1935_run24 0 0 1 8 (195128340053689) false = box17503_15_gram1935_left := by decide +kernel

private def box17503_15_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1935_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1935_right : Option (Grid 11) := box17503_15_gram1935_rightRows.map Grid.ofRows
private theorem box17503_15_gram1935_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1935_run24 0 0 1 8 (195128340053689) true = box17503_15_gram1935_right := by decide +kernel

private def box17503_15_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1935_left.bind (run row17503Orientation.signs 8 0x809440939043905292a1a251502121a095a893a891a851a850a8a94384a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1936_run0 : Option (Grid 11) := box17503_15_gram1936_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1936_run0_eq : (box17503_15_gram1935_left.bind (run row17503Orientation.signs 8 0x809440939043905292a1a251502121a095a893a891a851a850a8a94384a140a1a3814381a081a251803121a0)) = box17503_15_gram1936_run0 := by decide +kernel

private def box17503_15_gram1936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1936_run0.bind (run row17503Orientation.signs 8 0x809440939043905292a1a251502121a095a893a891a851a850a8a943))).map Grid.toRows)
private def box17503_15_gram1936_run8 : Option (Grid 11) := box17503_15_gram1936_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1936_run8_eq : (box17503_15_gram1936_run0.bind (run row17503Orientation.signs 8 0x809440939043905292a1a251502121a095a893a891a851a850a8a943)) = box17503_15_gram1936_run8 := by decide +kernel

private def box17503_15_gram1936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1936_run8.bind (run row17503Orientation.signs 6 0x809440939043905292a1a251))).map Grid.toRows)
private def box17503_15_gram1936_run16 : Option (Grid 11) := box17503_15_gram1936_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1936_run16_eq : (box17503_15_gram1936_run8.bind (run row17503Orientation.signs 6 0x809440939043905292a1a251)) = box17503_15_gram1936_run16 := by decide +kernel

private theorem box17503_15_gram1936_run : box17503_15_gram1935_left.bind (run row17503Orientation.signs 22 0x809440939043905292a1a251502121a095a893a891a851a850a8a94384a140a1a3814381a081a251803121a0) = box17503_15_gram1936_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809440939043905292a1a251502121a095a893a891a851a850a8a94384a140a1a3814381a081a251803121a0 box17503_15_gram1936_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939043905292a1a251502121a095a893a891a851a850a8a943 box17503_15_gram1936_run8_eq (box17503_15_gram1936_run16_eq))

def box17503_15_gram1936 : Tree 11 := .close 22 0x809440939043905292a1a251502121a095a893a891a851a850a8a94384a140a1a3814381a081a251803121a0
private theorem box17503_15_gram1936_checked : box17503_15_gram1936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1935_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1936_run (by decide +kernel)

private def box17503_15_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1935_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a25121a0321093a853a851a8a943a3814381a081803121a0))).map Grid.toRows)
private def box17503_15_gram1937_run0 : Option (Grid 11) := box17503_15_gram1937_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1937_run0_eq : (box17503_15_gram1935_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a25121a0321093a853a851a8a943a3814381a081803121a0)) = box17503_15_gram1937_run0 := by decide +kernel

private def box17503_15_gram1937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1937_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a25121a0321093a8))).map Grid.toRows)
private def box17503_15_gram1937_run8 : Option (Grid 11) := box17503_15_gram1937_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1937_run8_eq : (box17503_15_gram1937_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a25121a0321093a8)) = box17503_15_gram1937_run8 := by decide +kernel

private def box17503_15_gram1937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1937_run8.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_15_gram1937_run16 : Option (Grid 11) := box17503_15_gram1937_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1937_run16_eq : (box17503_15_gram1937_run8.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_15_gram1937_run16 := by decide +kernel

private theorem box17503_15_gram1937_run : box17503_15_gram1935_right.bind (run row17503Orientation.signs 19 0x321032542154429354a192a14351a25121a0321093a853a851a8a943a3814381a081803121a0) = box17503_15_gram1937_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032542154429354a192a14351a25121a0321093a853a851a8a943a3814381a081803121a0 box17503_15_gram1937_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032542154429354a192a14351a25121a0321093a8 box17503_15_gram1937_run8_eq (box17503_15_gram1937_run16_eq))

def box17503_15_gram1937 : Tree 11 := .close 19 0x321032542154429354a192a14351a25121a0321093a853a851a8a943a3814381a081803121a0
private theorem box17503_15_gram1937_checked : box17503_15_gram1937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1935_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1937_run (by decide +kernel)

def box17503_15_gram1935 : Tree 11 := .split 25 0xa285a25121a08295a25121a095a893a8a943924392a14351a251425121a093a854a1a251a94153a891a851a884a1a381a081 1 8 (195128340053689) box17503_15_gram1936 box17503_15_gram1937
private theorem box17503_15_gram1935_checked : box17503_15_gram1935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1934_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1935_run box17503_15_gram1935_left_eq box17503_15_gram1935_right_eq box17503_15_gram1936_checked box17503_15_gram1937_checked

private def box17503_15_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1934_right.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031215093a853a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1938_run0 : Option (Grid 11) := box17503_15_gram1938_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1938_run0_eq : (box17503_15_gram1934_right.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031215093a853a851a850a884a1a381a081)) = box17503_15_gram1938_run0 := by decide +kernel

private def box17503_15_gram1938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1938_run0.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031))).map Grid.toRows)
private def box17503_15_gram1938_run8 : Option (Grid 11) := box17503_15_gram1938_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1938_run8_eq : (box17503_15_gram1938_run0.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031)) = box17503_15_gram1938_run8 := by decide +kernel

private def box17503_15_gram1938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1938_run8.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5))).map Grid.toRows)
private def box17503_15_gram1938_run16 : Option (Grid 11) := box17503_15_gram1938_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1938_run16_eq : (box17503_15_gram1938_run8.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5)) = box17503_15_gram1938_run16 := by decide +kernel

private def box17503_15_gram1938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1938_run16.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a251))).map Grid.toRows)
private def box17503_15_gram1938_run24 : Option (Grid 11) := box17503_15_gram1938_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1938_run24_eq : (box17503_15_gram1938_run16.bind (run row17503Orientation.signs 8 0x928582a5a25121a0a25121a0a285a251)) = box17503_15_gram1938_run24 := by decide +kernel

private theorem box17503_15_gram1938_run : box17503_15_gram1934_right.bind (run row17503Orientation.signs 32 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031215093a853a851a850a884a1a381a081) = box17503_15_gram1938_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031215093a853a851a850a884a1a381a081 box17503_15_gram1938_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031 box17503_15_gram1938_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5 box17503_15_gram1938_run16_eq (box17503_15_gram1938_run24_eq)))

private def box17503_15_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1938_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1938_left : Option (Grid 11) := box17503_15_gram1938_leftRows.map Grid.ofRows
private theorem box17503_15_gram1938_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1938_run24 0 0 1 8 (195128340053689) false = box17503_15_gram1938_left := by decide +kernel

private def box17503_15_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1938_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1938_right : Option (Grid 11) := box17503_15_gram1938_rightRows.map Grid.ofRows
private theorem box17503_15_gram1938_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1938_run24 0 0 1 8 (195128340053689) true = box17503_15_gram1938_right := by decide +kernel

private def box17503_15_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1938_left.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a943905240a1a3814381a081a251803121a03210))).map Grid.toRows)
private def box17503_15_gram1939_run0 : Option (Grid 11) := box17503_15_gram1939_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1939_run0_eq : (box17503_15_gram1938_left.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a943905240a1a3814381a081a251803121a03210)) = box17503_15_gram1939_run0 := by decide +kernel

private def box17503_15_gram1939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1939_run0.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a9439052))).map Grid.toRows)
private def box17503_15_gram1939_run8 : Option (Grid 11) := box17503_15_gram1939_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1939_run8_eq : (box17503_15_gram1939_run0.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a9439052)) = box17503_15_gram1939_run8 := by decide +kernel

private def box17503_15_gram1939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1939_run8.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a8))).map Grid.toRows)
private def box17503_15_gram1939_run16 : Option (Grid 11) := box17503_15_gram1939_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1939_run16_eq : (box17503_15_gram1939_run8.bind (run row17503Orientation.signs 8 0x90439052953292a14381a25121a08490329095a893a853a8)) = box17503_15_gram1939_run16 := by decide +kernel

private def box17503_15_gram1939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1939_run16.bind (run row17503Orientation.signs 4 0x90439052953292a1))).map Grid.toRows)
private def box17503_15_gram1939_run24 : Option (Grid 11) := box17503_15_gram1939_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1939_run24_eq : (box17503_15_gram1939_run16.bind (run row17503Orientation.signs 4 0x90439052953292a1)) = box17503_15_gram1939_run24 := by decide +kernel

private theorem box17503_15_gram1939_run : box17503_15_gram1938_left.bind (run row17503Orientation.signs 28 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a943905240a1a3814381a081a251803121a03210) = box17503_15_gram1939_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a943905240a1a3814381a081a251803121a03210 box17503_15_gram1939_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a9439052 box17503_15_gram1939_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90439052953292a14381a25121a08490329095a893a853a8 box17503_15_gram1939_run16_eq (box17503_15_gram1939_run24_eq)))

def box17503_15_gram1939 : Tree 11 := .close 28 0x90439052953292a14381a25121a08490329095a893a853a892a891a851a890a850a882a5a943905240a1a3814381a081a251803121a03210
private theorem box17503_15_gram1939_checked : box17503_15_gram1939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1938_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1939_run (by decide +kernel)

private def box17503_15_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1938_right.bind (run row17503Orientation.signs 8 0x809440939043905292a1502121a095a893a891a851a850a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1940_run0 : Option (Grid 11) := box17503_15_gram1940_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1940_run0_eq : (box17503_15_gram1938_right.bind (run row17503Orientation.signs 8 0x809440939043905292a1502121a095a893a891a851a850a8a94340a1a3814381a0818031)) = box17503_15_gram1940_run0 := by decide +kernel

private def box17503_15_gram1940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1940_run0.bind (run row17503Orientation.signs 8 0x809440939043905292a1502121a095a893a891a8))).map Grid.toRows)
private def box17503_15_gram1940_run8 : Option (Grid 11) := box17503_15_gram1940_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1940_run8_eq : (box17503_15_gram1940_run0.bind (run row17503Orientation.signs 8 0x809440939043905292a1502121a095a893a891a8)) = box17503_15_gram1940_run8 := by decide +kernel

private def box17503_15_gram1940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1940_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_15_gram1940_run16 : Option (Grid 11) := box17503_15_gram1940_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1940_run16_eq : (box17503_15_gram1940_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_15_gram1940_run16 := by decide +kernel

private theorem box17503_15_gram1940_run : box17503_15_gram1938_right.bind (run row17503Orientation.signs 18 0x809440939043905292a1502121a095a893a891a851a850a8a94340a1a3814381a0818031) = box17503_15_gram1940_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809440939043905292a1502121a095a893a891a851a850a8a94340a1a3814381a0818031 box17503_15_gram1940_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809440939043905292a1502121a095a893a891a8 box17503_15_gram1940_run8_eq (box17503_15_gram1940_run16_eq))

def box17503_15_gram1940 : Tree 11 := .close 18 0x809440939043905292a1502121a095a893a891a851a850a8a94340a1a3814381a0818031
private theorem box17503_15_gram1940_checked : box17503_15_gram1940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1938_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1940_run (by decide +kernel)

def box17503_15_gram1938 : Tree 11 := .split 32 0x928582a5a25121a0a25121a0a285a25121a082959285a25121a095a893a882a5a943a25121a093a8a9434381a2515031215093a853a851a850a884a1a381a081 1 8 (195128340053689) box17503_15_gram1939 box17503_15_gram1940
private theorem box17503_15_gram1938_checked : box17503_15_gram1938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1934_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1938_run box17503_15_gram1938_left_eq box17503_15_gram1938_right_eq box17503_15_gram1939_checked box17503_15_gram1940_checked

def box17503_15_gram1934 : Tree 11 := .split 0 0x0 8 10 (-59891209889708) box17503_15_gram1935 box17503_15_gram1938
private theorem box17503_15_gram1934_checked : box17503_15_gram1934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1933_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1934_run box17503_15_gram1934_left_eq box17503_15_gram1934_right_eq box17503_15_gram1935_checked box17503_15_gram1938_checked

private def box17503_15_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1933_right.bind (run row17503Orientation.signs 6 0x54a1a941503191a891a451a4))).map Grid.toRows)
private def box17503_15_gram1941_run0 : Option (Grid 11) := box17503_15_gram1941_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1941_run0_eq : (box17503_15_gram1933_right.bind (run row17503Orientation.signs 6 0x54a1a941503191a891a451a4)) = box17503_15_gram1941_run0 := by decide +kernel

private theorem box17503_15_gram1941_run : box17503_15_gram1933_right.bind (run row17503Orientation.signs 6 0x54a1a941503191a891a451a4) = box17503_15_gram1941_run0 :=
  box17503_15_gram1941_run0_eq

private def box17503_15_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1941_run0 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1941_left : Option (Grid 11) := box17503_15_gram1941_leftRows.map Grid.ofRows
private theorem box17503_15_gram1941_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1941_run0 0 0 8 10 (-59891209889708) false = box17503_15_gram1941_left := by decide +kernel

private def box17503_15_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1941_run0 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1941_right : Option (Grid 11) := box17503_15_gram1941_rightRows.map Grid.ofRows
private theorem box17503_15_gram1941_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1941_run0 0 0 8 10 (-59891209889708) true = box17503_15_gram1941_right := by decide +kernel

private def box17503_15_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1941_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8a94354a14351503193a853a851a8a381))).map Grid.toRows)
private def box17503_15_gram1942_run0 : Option (Grid 11) := box17503_15_gram1942_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1942_run0_eq : (box17503_15_gram1941_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8a94354a14351503193a853a851a8a381)) = box17503_15_gram1942_run0 := by decide +kernel

private def box17503_15_gram1942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1942_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8))).map Grid.toRows)
private def box17503_15_gram1942_run8 : Option (Grid 11) := box17503_15_gram1942_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1942_run8_eq : (box17503_15_gram1942_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8)) = box17503_15_gram1942_run8 := by decide +kernel

private def box17503_15_gram1942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1942_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295))).map Grid.toRows)
private def box17503_15_gram1942_run16 : Option (Grid 11) := box17503_15_gram1942_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1942_run16_eq : (box17503_15_gram1942_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295)) = box17503_15_gram1942_run16 := by decide +kernel

private def box17503_15_gram1942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1942_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1))).map Grid.toRows)
private def box17503_15_gram1942_run24 : Option (Grid 11) := box17503_15_gram1942_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1942_run24_eq : (box17503_15_gram1942_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a1)) = box17503_15_gram1942_run24 := by decide +kernel

private theorem box17503_15_gram1942_run : box17503_15_gram1941_left.bind (run row17503Orientation.signs 32 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8a94354a14351503193a853a851a8a381) = box17503_15_gram1942_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8a94354a14351503193a853a851a8a381 box17503_15_gram1942_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8 box17503_15_gram1942_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295 box17503_15_gram1942_run16_eq (box17503_15_gram1942_run24_eq)))

def box17503_15_gram1942 : Tree 11 := .close 32 0xa251a2412130321032542154429392a1a2512130321093a832a8429682a58295a94392a14351a251215064a995a893a8a94354a14351503193a853a851a8a381
private theorem box17503_15_gram1942_checked : box17503_15_gram1942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1941_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1942_run (by decide +kernel)

private def box17503_15_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1941_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a893a853a891a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_15_gram1943_run0 : Option (Grid 11) := box17503_15_gram1943_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run0_eq : (box17503_15_gram1941_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a893a853a891a851a850a840a1a381a081)) = box17503_15_gram1943_run0 := by decide +kernel

private def box17503_15_gram1943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a8))).map Grid.toRows)
private def box17503_15_gram1943_run8 : Option (Grid 11) := box17503_15_gram1943_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run8_eq : (box17503_15_gram1943_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a8)) = box17503_15_gram1943_run8 := by decide +kernel

private def box17503_15_gram1943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a943))).map Grid.toRows)
private def box17503_15_gram1943_run16 : Option (Grid 11) := box17503_15_gram1943_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run16_eq : (box17503_15_gram1943_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a943)) = box17503_15_gram1943_run16 := by decide +kernel

private def box17503_15_gram1943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351))).map Grid.toRows)
private def box17503_15_gram1943_run24 : Option (Grid 11) := box17503_15_gram1943_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run24_eq : (box17503_15_gram1943_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351)) = box17503_15_gram1943_run24 := by decide +kernel

private def box17503_15_gram1943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a8))).map Grid.toRows)
private def box17503_15_gram1943_run32 : Option (Grid 11) := box17503_15_gram1943_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run32_eq : (box17503_15_gram1943_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a8)) = box17503_15_gram1943_run32 := by decide +kernel

private def box17503_15_gram1943_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a0))).map Grid.toRows)
private def box17503_15_gram1943_run40 : Option (Grid 11) := box17503_15_gram1943_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run40_eq : (box17503_15_gram1943_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a0)) = box17503_15_gram1943_run40 := by decide +kernel

private def box17503_15_gram1943_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run40.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a941918021303210))).map Grid.toRows)
private def box17503_15_gram1943_run48 : Option (Grid 11) := box17503_15_gram1943_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run48_eq : (box17503_15_gram1943_run40.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a832a842968295a251a941918021303210)) = box17503_15_gram1943_run48 := by decide +kernel

private def box17503_15_gram1943_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run48.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a8))).map Grid.toRows)
private def box17503_15_gram1943_run56 : Option (Grid 11) := box17503_15_gram1943_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run56_eq : (box17503_15_gram1943_run48.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321093a8)) = box17503_15_gram1943_run56 := by decide +kernel

private def box17503_15_gram1943_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1943_run56.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram1943_run64 : Option (Grid 11) := box17503_15_gram1943_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1943_run64_eq : (box17503_15_gram1943_run56.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram1943_run64 := by decide +kernel

private theorem box17503_15_gram1943_run : box17503_15_gram1941_right.bind (run row17503Orientation.signs 65 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a893a853a891a851a850a840a1a381a081) = box17503_15_gram1943_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a893a853a891a851a850a840a1a381a081 box17503_15_gram1943_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a8 box17503_15_gram1943_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a943 box17503_15_gram1943_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351 box17503_15_gram1943_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a8 box17503_15_gram1943_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a0 box17503_15_gram1943_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x312032542154429392a1a2512130321093a832a842968295a251a941918021303210 box17503_15_gram1943_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x312032542154429392a1a2512130321093a8 box17503_15_gram1943_run56_eq (box17503_15_gram1943_run64_eq))))))))

def box17503_15_gram1943 : Tree 11 := .close 65 0x312032542154429392a1a2512130321093a832a842968295a251a94191802130321064a995a832a882a59052a251a94121a091808295a28592859052a251215095a892a8509882a58295a943904390524351a251215095a893a892a882a58295a94354a192a190a14351a2515031215095a893a853a891a851a850a840a1a381a081
private theorem box17503_15_gram1943_checked : box17503_15_gram1943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1941_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1943_run (by decide +kernel)

def box17503_15_gram1941 : Tree 11 := .split 6 0x54a1a941503191a891a451a4 8 10 (-59891209889708) box17503_15_gram1942 box17503_15_gram1943
private theorem box17503_15_gram1941_checked : box17503_15_gram1941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1933_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1941_run box17503_15_gram1941_left_eq box17503_15_gram1941_right_eq box17503_15_gram1942_checked box17503_15_gram1943_checked

def box17503_15_gram1933 : Tree 11 := .split 9 0x954354a1938153a891a851a8a38143818031 1 10 (133563052548788) box17503_15_gram1934 box17503_15_gram1941
private theorem box17503_15_gram1933_checked : box17503_15_gram1933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1925_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1933_run box17503_15_gram1933_left_eq box17503_15_gram1933_right_eq box17503_15_gram1934_checked box17503_15_gram1941_checked

def box17503_15_gram1925 : Tree 11 := .split 2 0xa94191a8 1 8 (189161105121101) box17503_15_gram1926 box17503_15_gram1933
theorem box17503_15_gram1925_checked : box17503_15_gram1925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1903_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1925_run box17503_15_gram1925_left_eq box17503_15_gram1925_right_eq box17503_15_gram1926_checked box17503_15_gram1933_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

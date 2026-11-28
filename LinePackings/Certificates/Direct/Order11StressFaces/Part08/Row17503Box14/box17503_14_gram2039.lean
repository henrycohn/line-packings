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
private theorem box17503_14_gram2039_run : box17503_14_gram2038_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2038_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2038_left

private def box17503_14_gram2039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2038_left 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2039_left : Option (Grid 11) := box17503_14_gram2039_leftRows.map Grid.ofRows
private theorem box17503_14_gram2039_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2038_left 0 0 8 10 (-40397740279893) false = box17503_14_gram2039_left := by decide +kernel

private def box17503_14_gram2039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2038_left 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2039_right : Option (Grid 11) := box17503_14_gram2039_rightRows.map Grid.ofRows
private theorem box17503_14_gram2039_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2038_left 0 0 8 10 (-40397740279893) true = box17503_14_gram2039_right := by decide +kernel

private def box17503_14_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2039_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram2040_run0 : Option (Grid 11) := box17503_14_gram2040_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2040_run0_eq : (box17503_14_gram2039_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram2040_run0 := by decide +kernel

private theorem box17503_14_gram2040_run : box17503_14_gram2039_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram2040_run0 :=
  box17503_14_gram2040_run0_eq

private def box17503_14_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2040_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2040_left : Option (Grid 11) := box17503_14_gram2040_leftRows.map Grid.ofRows
private theorem box17503_14_gram2040_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2040_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2040_left := by decide +kernel

private def box17503_14_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2040_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2040_right : Option (Grid 11) := box17503_14_gram2040_rightRows.map Grid.ofRows
private theorem box17503_14_gram2040_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2040_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2040_right := by decide +kernel

private def box17503_14_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2040_left.bind (run row17503Orientation.signs 2 0xa9418031))).map Grid.toRows)
private def box17503_14_gram2041_run0 : Option (Grid 11) := box17503_14_gram2041_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2041_run0_eq : (box17503_14_gram2040_left.bind (run row17503Orientation.signs 2 0xa9418031)) = box17503_14_gram2041_run0 := by decide +kernel

private theorem box17503_14_gram2041_run : box17503_14_gram2040_left.bind (run row17503Orientation.signs 2 0xa9418031) = box17503_14_gram2041_run0 :=
  box17503_14_gram2041_run0_eq

private def box17503_14_gram2041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2041_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2041_left : Option (Grid 11) := box17503_14_gram2041_leftRows.map Grid.ofRows
private theorem box17503_14_gram2041_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2041_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2041_left := by decide +kernel

private def box17503_14_gram2041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2041_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2041_right : Option (Grid 11) := box17503_14_gram2041_rightRows.map Grid.ofRows
private theorem box17503_14_gram2041_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2041_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2041_right := by decide +kernel

private def box17503_14_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2041_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a14381a25193a853a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram2042_run0 : Option (Grid 11) := box17503_14_gram2042_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2042_run0_eq : (box17503_14_gram2041_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a14381a25193a853a851a884a1a381a081)) = box17503_14_gram2042_run0 := by decide +kernel

private def box17503_14_gram2042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a1))).map Grid.toRows)
private def box17503_14_gram2042_run8 : Option (Grid 11) := box17503_14_gram2042_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2042_run8_eq : (box17503_14_gram2042_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a1)) = box17503_14_gram2042_run8 := by decide +kernel

private def box17503_14_gram2042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2042_run16 : Option (Grid 11) := box17503_14_gram2042_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2042_run16_eq : (box17503_14_gram2042_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0)) = box17503_14_gram2042_run16 := by decide +kernel

private def box17503_14_gram2042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285))).map Grid.toRows)
private def box17503_14_gram2042_run24 : Option (Grid 11) := box17503_14_gram2042_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2042_run24_eq : (box17503_14_gram2042_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285)) = box17503_14_gram2042_run24 := by decide +kernel

private def box17503_14_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_run24.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2042_run32 : Option (Grid 11) := box17503_14_gram2042_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2042_run32_eq : (box17503_14_gram2042_run24.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2042_run32 := by decide +kernel

private theorem box17503_14_gram2042_run : box17503_14_gram2041_left.bind (run row17503Orientation.signs 36 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a14381a25193a853a851a884a1a381a081) = box17503_14_gram2042_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a14381a25193a853a851a884a1a381a081 box17503_14_gram2042_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a1 box17503_14_gram2042_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0 box17503_14_gram2042_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285 box17503_14_gram2042_run24_eq (box17503_14_gram2042_run32_eq))))

private def box17503_14_gram2042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2042_run32 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2042_left : Option (Grid 11) := box17503_14_gram2042_leftRows.map Grid.ofRows
private theorem box17503_14_gram2042_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2042_run32 0 0 8 10 (-46561892958370) false = box17503_14_gram2042_left := by decide +kernel

private def box17503_14_gram2042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2042_run32 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2042_right : Option (Grid 11) := box17503_14_gram2042_rightRows.map Grid.ofRows
private theorem box17503_14_gram2042_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2042_run32 0 0 8 10 (-46561892958370) true = box17503_14_gram2042_right := by decide +kernel

private def box17503_14_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8a28592859184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2043_run0 : Option (Grid 11) := box17503_14_gram2043_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2043_run0_eq : (box17503_14_gram2042_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8a28592859184a94384a140a1a381a081)) = box17503_14_gram2043_run0 := by decide +kernel

private def box17503_14_gram2043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2043_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8))).map Grid.toRows)
private def box17503_14_gram2043_run8 : Option (Grid 11) := box17503_14_gram2043_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2043_run8_eq : (box17503_14_gram2043_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8)) = box17503_14_gram2043_run8 := by decide +kernel

private def box17503_14_gram2043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2043_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a8))).map Grid.toRows)
private def box17503_14_gram2043_run16 : Option (Grid 11) := box17503_14_gram2043_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2043_run16_eq : (box17503_14_gram2043_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a9809140913093a8)) = box17503_14_gram2043_run16 := by decide +kernel

private def box17503_14_gram2043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2043_run16.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_14_gram2043_run24 : Option (Grid 11) := box17503_14_gram2043_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2043_run24_eq : (box17503_14_gram2043_run16.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_14_gram2043_run24 := by decide +kernel

private theorem box17503_14_gram2043_run : box17503_14_gram2042_left.bind (run row17503Orientation.signs 27 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8a28592859184a94384a140a1a381a081) = box17503_14_gram2043_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8a28592859184a94384a140a1a381a081 box17503_14_gram2043_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8 box17503_14_gram2043_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a150a1a941a04121a0a9809140913093a8 box17503_14_gram2043_run16_eq (box17503_14_gram2043_run24_eq)))

def box17503_14_gram2043 : Tree 11 := .close 27 0x905292a190a150a1a941a04121a0a9809140913093a84098a94390439052438195a893a850a8a28592859184a94384a140a1a381a081
private theorem box17503_14_gram2043_checked : box17503_14_gram2043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2042_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2043_run (by decide +kernel)

private def box17503_14_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2042_right.bind (run row17503Orientation.signs 8 0xa0414098905295a850a89285a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2044_run0 : Option (Grid 11) := box17503_14_gram2044_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2044_run0_eq : (box17503_14_gram2042_right.bind (run row17503Orientation.signs 8 0xa0414098905295a850a89285a94384a1a381a08182a0)) = box17503_14_gram2044_run0 := by decide +kernel

private def box17503_14_gram2044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2044_run0.bind (run row17503Orientation.signs 3 0xa04140989052))).map Grid.toRows)
private def box17503_14_gram2044_run8 : Option (Grid 11) := box17503_14_gram2044_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2044_run8_eq : (box17503_14_gram2044_run0.bind (run row17503Orientation.signs 3 0xa04140989052)) = box17503_14_gram2044_run8 := by decide +kernel

private theorem box17503_14_gram2044_run : box17503_14_gram2042_right.bind (run row17503Orientation.signs 11 0xa0414098905295a850a89285a94384a1a381a08182a0) = box17503_14_gram2044_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0414098905295a850a89285a94384a1a381a08182a0 box17503_14_gram2044_run0_eq (box17503_14_gram2044_run8_eq)

def box17503_14_gram2044 : Tree 11 := .close 11 0xa0414098905295a850a89285a94384a1a381a08182a0
private theorem box17503_14_gram2044_checked : box17503_14_gram2044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2042_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2044_run (by decide +kernel)

def box17503_14_gram2042 : Tree 11 := .split 36 0xa28582a0a28582a0a28582a0a28582a0a28582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a093a8a28582a0a943954354a14381a25193a853a851a884a1a381a081 8 10 (-46561892958370) box17503_14_gram2043 box17503_14_gram2044
private theorem box17503_14_gram2042_checked : box17503_14_gram2042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2041_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2042_run box17503_14_gram2042_left_eq box17503_14_gram2042_right_eq box17503_14_gram2043_checked box17503_14_gram2044_checked

private def box17503_14_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2041_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381))).map Grid.toRows)
private def box17503_14_gram2045_run0 : Option (Grid 11) := box17503_14_gram2045_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2045_run0_eq : (box17503_14_gram2041_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381)) = box17503_14_gram2045_run0 := by decide +kernel

private def box17503_14_gram2045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2045_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_14_gram2045_run8 : Option (Grid 11) := box17503_14_gram2045_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2045_run8_eq : (box17503_14_gram2045_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_14_gram2045_run8 := by decide +kernel

private theorem box17503_14_gram2045_run : box17503_14_gram2041_right.bind (run row17503Orientation.signs 10 0x93a8a943954354a1438193a853a851a884a1a381) = box17503_14_gram2045_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a943954354a1438193a853a851a884a1a381 box17503_14_gram2045_run0_eq (box17503_14_gram2045_run8_eq)

private def box17503_14_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2045_run8 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2045_left : Option (Grid 11) := box17503_14_gram2045_leftRows.map Grid.ofRows
private theorem box17503_14_gram2045_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2045_run8 0 0 8 10 (-46561892958370) false = box17503_14_gram2045_left := by decide +kernel

private def box17503_14_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2045_run8 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2045_right : Option (Grid 11) := box17503_14_gram2045_rightRows.map Grid.ofRows
private theorem box17503_14_gram2045_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2045_run8 0 0 8 10 (-46561892958370) true = box17503_14_gram2045_right := by decide +kernel

private def box17503_14_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2045_left.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2046_run0 : Option (Grid 11) := box17503_14_gram2046_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2046_run0_eq : (box17503_14_gram2045_left.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2046_run0 := by decide +kernel

private def box17503_14_gram2046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2046_run0.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a8))).map Grid.toRows)
private def box17503_14_gram2046_run8 : Option (Grid 11) := box17503_14_gram2046_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2046_run8_eq : (box17503_14_gram2046_run0.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a8)) = box17503_14_gram2046_run8 := by decide +kernel

private def box17503_14_gram2046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2046_run8.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043))).map Grid.toRows)
private def box17503_14_gram2046_run16 : Option (Grid 11) := box17503_14_gram2046_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2046_run16_eq : (box17503_14_gram2046_run8.bind (run row17503Orientation.signs 8 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043)) = box17503_14_gram2046_run16 := by decide +kernel

private def box17503_14_gram2046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2046_run16.bind (run row17503Orientation.signs 7 0x9084905292a180a150a140a1a251))).map Grid.toRows)
private def box17503_14_gram2046_run24 : Option (Grid 11) := box17503_14_gram2046_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2046_run24_eq : (box17503_14_gram2046_run16.bind (run row17503Orientation.signs 7 0x9084905292a180a150a140a1a251)) = box17503_14_gram2046_run24 := by decide +kernel

private theorem box17503_14_gram2046_run : box17503_14_gram2045_left.bind (run row17503Orientation.signs 31 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081) = box17503_14_gram2046_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081 box17503_14_gram2046_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a8 box17503_14_gram2046_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043 box17503_14_gram2046_run16_eq (box17503_14_gram2046_run24_eq)))

def box17503_14_gram2046 : Tree 11 := .close 31 0x9084905292a180a150a140a1a251a04121a08490913095a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2046_checked : box17503_14_gram2046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2045_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2046_run (by decide +kernel)

private def box17503_14_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2045_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251215095a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2047_run0 : Option (Grid 11) := box17503_14_gram2047_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2047_run0_eq : (box17503_14_gram2045_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251215095a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2047_run0 := by decide +kernel

private def box17503_14_gram2047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2047_run0.bind (run row17503Orientation.signs 7 0x40988094905292a1a251215095a8))).map Grid.toRows)
private def box17503_14_gram2047_run8 : Option (Grid 11) := box17503_14_gram2047_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2047_run8_eq : (box17503_14_gram2047_run0.bind (run row17503Orientation.signs 7 0x40988094905292a1a251215095a8)) = box17503_14_gram2047_run8 := by decide +kernel

private theorem box17503_14_gram2047_run : box17503_14_gram2045_right.bind (run row17503Orientation.signs 15 0x40988094905292a1a251215095a851a850a89184a94384a140a1a381a081) = box17503_14_gram2047_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x40988094905292a1a251215095a851a850a89184a94384a140a1a381a081 box17503_14_gram2047_run0_eq (box17503_14_gram2047_run8_eq)

def box17503_14_gram2047 : Tree 11 := .close 15 0x40988094905292a1a251215095a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2047_checked : box17503_14_gram2047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2045_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2047_run (by decide +kernel)

def box17503_14_gram2045 : Tree 11 := .split 10 0x93a8a943954354a1438193a853a851a884a1a381 8 10 (-46561892958370) box17503_14_gram2046 box17503_14_gram2047
private theorem box17503_14_gram2045_checked : box17503_14_gram2045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2041_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2045_run box17503_14_gram2045_left_eq box17503_14_gram2045_right_eq box17503_14_gram2046_checked box17503_14_gram2047_checked

def box17503_14_gram2041 : Tree 11 := .split 2 0xa9418031 1 10 (132860030457040) box17503_14_gram2042 box17503_14_gram2045
private theorem box17503_14_gram2041_checked : box17503_14_gram2041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2040_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2041_run box17503_14_gram2041_left_eq box17503_14_gram2041_right_eq box17503_14_gram2042_checked box17503_14_gram2045_checked

private def box17503_14_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2040_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram2048_run0 : Option (Grid 11) := box17503_14_gram2048_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2048_run0_eq : (box17503_14_gram2040_right.bind (run row17503Orientation.signs 8 0x954393a854a14381a94153a891a851a884a1a3818031)) = box17503_14_gram2048_run0 := by decide +kernel

private def box17503_14_gram2048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2048_run0.bind (run row17503Orientation.signs 3 0x954393a854a1))).map Grid.toRows)
private def box17503_14_gram2048_run8 : Option (Grid 11) := box17503_14_gram2048_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2048_run8_eq : (box17503_14_gram2048_run0.bind (run row17503Orientation.signs 3 0x954393a854a1)) = box17503_14_gram2048_run8 := by decide +kernel

private theorem box17503_14_gram2048_run : box17503_14_gram2040_right.bind (run row17503Orientation.signs 11 0x954393a854a14381a94153a891a851a884a1a3818031) = box17503_14_gram2048_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954393a854a14381a94153a891a851a884a1a3818031 box17503_14_gram2048_run0_eq (box17503_14_gram2048_run8_eq)

private def box17503_14_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2048_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2048_left : Option (Grid 11) := box17503_14_gram2048_leftRows.map Grid.ofRows
private theorem box17503_14_gram2048_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2048_run8 0 0 1 10 (132860030457040) false = box17503_14_gram2048_left := by decide +kernel

private def box17503_14_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2048_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2048_right : Option (Grid 11) := box17503_14_gram2048_rightRows.map Grid.ofRows
private theorem box17503_14_gram2048_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2048_run8 0 0 1 10 (132860030457040) true = box17503_14_gram2048_right := by decide +kernel

private def box17503_14_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2048_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943438184a1a381))).map Grid.toRows)
private def box17503_14_gram2049_run0 : Option (Grid 11) := box17503_14_gram2049_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2049_run0_eq : (box17503_14_gram2048_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943438184a1a381)) = box17503_14_gram2049_run0 := by decide +kernel

private def box17503_14_gram2049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2049_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram2049_run8 : Option (Grid 11) := box17503_14_gram2049_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2049_run8_eq : (box17503_14_gram2049_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram2049_run8 := by decide +kernel

private theorem box17503_14_gram2049_run : box17503_14_gram2048_left.bind (run row17503Orientation.signs 9 0x93a8a94393a8a94393a8a943438184a1a381) = box17503_14_gram2049_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a94393a8a94393a8a943438184a1a381 box17503_14_gram2049_run0_eq (box17503_14_gram2049_run8_eq)

private def box17503_14_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2049_run8 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2049_left : Option (Grid 11) := box17503_14_gram2049_leftRows.map Grid.ofRows
private theorem box17503_14_gram2049_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2049_run8 0 0 8 10 (-46561892958370) false = box17503_14_gram2049_left := by decide +kernel

private def box17503_14_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2049_run8 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2049_right : Option (Grid 11) := box17503_14_gram2049_rightRows.map Grid.ofRows
private theorem box17503_14_gram2049_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2049_run8 0 0 8 10 (-46561892958370) true = box17503_14_gram2049_right := by decide +kernel

private def box17503_14_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2049_left.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2050_run0 : Option (Grid 11) := box17503_14_gram2050_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run0_eq : (box17503_14_gram2049_left.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2050_run0 := by decide +kernel

private def box17503_14_gram2050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram2050_run8 : Option (Grid 11) := box17503_14_gram2050_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run8_eq : (box17503_14_gram2050_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a8)) = box17503_14_gram2050_run8 := by decide +kernel

private def box17503_14_gram2050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a1))).map Grid.toRows)
private def box17503_14_gram2050_run16 : Option (Grid 11) := box17503_14_gram2050_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run16_eq : (box17503_14_gram2050_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a1)) = box17503_14_gram2050_run16 := by decide +kernel

private def box17503_14_gram2050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a084909130))).map Grid.toRows)
private def box17503_14_gram2050_run24 : Option (Grid 11) := box17503_14_gram2050_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run24_eq : (box17503_14_gram2050_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a084909130)) = box17503_14_gram2050_run24 := by decide +kernel

private def box17503_14_gram2050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run24.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043))).map Grid.toRows)
private def box17503_14_gram2050_run32 : Option (Grid 11) := box17503_14_gram2050_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run32_eq : (box17503_14_gram2050_run24.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043)) = box17503_14_gram2050_run32 := by decide +kernel

private def box17503_14_gram2050_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run32.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a08490))).map Grid.toRows)
private def box17503_14_gram2050_run40 : Option (Grid 11) := box17503_14_gram2050_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run40_eq : (box17503_14_gram2050_run32.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a08490)) = box17503_14_gram2050_run40 := by decide +kernel

private def box17503_14_gram2050_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run40.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a9849052))).map Grid.toRows)
private def box17503_14_gram2050_run48 : Option (Grid 11) := box17503_14_gram2050_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run48_eq : (box17503_14_gram2050_run40.bind (run row17503Orientation.signs 8 0x84208410421082a9a298409882a58094a9849052)) = box17503_14_gram2050_run48 := by decide +kernel

private def box17503_14_gram2050_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2050_run48.bind (run row17503Orientation.signs 2 0x84208410))).map Grid.toRows)
private def box17503_14_gram2050_run56 : Option (Grid 11) := box17503_14_gram2050_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2050_run56_eq : (box17503_14_gram2050_run48.bind (run row17503Orientation.signs 2 0x84208410)) = box17503_14_gram2050_run56 := by decide +kernel

private theorem box17503_14_gram2050_run : box17503_14_gram2049_left.bind (run row17503Orientation.signs 58 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_14_gram2050_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_14_gram2050_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a8 box17503_14_gram2050_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a1 box17503_14_gram2050_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a084909130 box17503_14_gram2050_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043 box17503_14_gram2050_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a08490 box17503_14_gram2050_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x84208410421082a9a298409882a58094a9849052 box17503_14_gram2050_run48_eq (box17503_14_gram2050_run56_eq)))))))

def box17503_14_gram2050 : Tree 11 := .close 58 0x84208410421082a9a298409882a58094a984905292a150a1a2514251a941a04121a084909180913095a8409882959184a9439043905292a14381a251a04121a08490913095a893a84098a9439043905254a192a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2050_checked : box17503_14_gram2050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2049_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2050_run (by decide +kernel)

private def box17503_14_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2049_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2051_run0 : Option (Grid 11) := box17503_14_gram2051_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2051_run0_eq : (box17503_14_gram2049_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2051_run0 := by decide +kernel

private def box17503_14_gram2051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2051_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a8))).map Grid.toRows)
private def box17503_14_gram2051_run8 : Option (Grid 11) := box17503_14_gram2051_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2051_run8_eq : (box17503_14_gram2051_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a8)) = box17503_14_gram2051_run8 := by decide +kernel

private def box17503_14_gram2051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2051_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a041849021505098))).map Grid.toRows)
private def box17503_14_gram2051_run16 : Option (Grid 11) := box17503_14_gram2051_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2051_run16_eq : (box17503_14_gram2051_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a041849021505098)) = box17503_14_gram2051_run16 := by decide +kernel

private def box17503_14_gram2051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2051_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_14_gram2051_run24 : Option (Grid 11) := box17503_14_gram2051_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2051_run24_eq : (box17503_14_gram2051_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_14_gram2051_run24 := by decide +kernel

private theorem box17503_14_gram2051_run : box17503_14_gram2049_right.bind (run row17503Orientation.signs 26 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081) = box17503_14_gram2051_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081 box17503_14_gram2051_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a8 box17503_14_gram2051_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a150a140a1a251a041849021505098 box17503_14_gram2051_run16_eq (box17503_14_gram2051_run24_eq)))

def box17503_14_gram2051 : Tree 11 := .close 26 0x8094905292a150a140a1a251a0418490215050984098905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2051_checked : box17503_14_gram2051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2049_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2051_run (by decide +kernel)

def box17503_14_gram2049 : Tree 11 := .split 9 0x93a8a94393a8a94393a8a943438184a1a381 8 10 (-46561892958370) box17503_14_gram2050 box17503_14_gram2051
private theorem box17503_14_gram2049_checked : box17503_14_gram2049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2048_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2049_run box17503_14_gram2049_left_eq box17503_14_gram2049_right_eq box17503_14_gram2050_checked box17503_14_gram2051_checked

private def box17503_14_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2048_right.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a853a851a891a451a4a94384a1a381))).map Grid.toRows)
private def box17503_14_gram2052_run0 : Option (Grid 11) := box17503_14_gram2052_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2052_run0_eq : (box17503_14_gram2048_right.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a853a851a891a451a4a94384a1a381)) = box17503_14_gram2052_run0 := by decide +kernel

private def box17503_14_gram2052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2052_run0.bind (run row17503Orientation.signs 4 0x93a8a94343815031))).map Grid.toRows)
private def box17503_14_gram2052_run8 : Option (Grid 11) := box17503_14_gram2052_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2052_run8_eq : (box17503_14_gram2052_run0.bind (run row17503Orientation.signs 4 0x93a8a94343815031)) = box17503_14_gram2052_run8 := by decide +kernel

private theorem box17503_14_gram2052_run : box17503_14_gram2048_right.bind (run row17503Orientation.signs 12 0x93a8a9434381503193a853a851a891a451a4a94384a1a381) = box17503_14_gram2052_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a9434381503193a853a851a891a451a4a94384a1a381 box17503_14_gram2052_run0_eq (box17503_14_gram2052_run8_eq)

private def box17503_14_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2052_run8 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2052_left : Option (Grid 11) := box17503_14_gram2052_leftRows.map Grid.ofRows
private theorem box17503_14_gram2052_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2052_run8 0 0 8 10 (-46561892958370) false = box17503_14_gram2052_left := by decide +kernel

private def box17503_14_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2052_run8 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2052_right : Option (Grid 11) := box17503_14_gram2052_rightRows.map Grid.ofRows
private theorem box17503_14_gram2052_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2052_run8 0 0 8 10 (-46561892958370) true = box17503_14_gram2052_right := by decide +kernel

private def box17503_14_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2052_left.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2053_run0 : Option (Grid 11) := box17503_14_gram2053_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run0_eq : (box17503_14_gram2052_left.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_14_gram2053_run0 := by decide +kernel

private def box17503_14_gram2053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run0.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2053_run8 : Option (Grid 11) := box17503_14_gram2053_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run8_eq : (box17503_14_gram2053_run0.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a8)) = box17503_14_gram2053_run8 := by decide +kernel

private def box17503_14_gram2053_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run8.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a1))).map Grid.toRows)
private def box17503_14_gram2053_run16 : Option (Grid 11) := box17503_14_gram2053_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run16_eq : (box17503_14_gram2053_run8.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a1)) = box17503_14_gram2053_run16 := by decide +kernel

private def box17503_14_gram2053_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run16.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a091809130))).map Grid.toRows)
private def box17503_14_gram2053_run24 : Option (Grid 11) := box17503_14_gram2053_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run24_eq : (box17503_14_gram2053_run16.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a091809130)) = box17503_14_gram2053_run24 := by decide +kernel

private def box17503_14_gram2053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run24.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285))).map Grid.toRows)
private def box17503_14_gram2053_run32 : Option (Grid 11) := box17503_14_gram2053_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run32_eq : (box17503_14_gram2053_run24.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285)) = box17503_14_gram2053_run32 := by decide +kernel

private def box17503_14_gram2053_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run32.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a041))).map Grid.toRows)
private def box17503_14_gram2053_run40 : Option (Grid 11) := box17503_14_gram2053_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run40_eq : (box17503_14_gram2053_run32.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a041)) = box17503_14_gram2053_run40 := by decide +kernel

private def box17503_14_gram2053_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run40.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043))).map Grid.toRows)
private def box17503_14_gram2053_run48 : Option (Grid 11) := box17503_14_gram2053_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run48_eq : (box17503_14_gram2053_run40.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043)) = box17503_14_gram2053_run48 := by decide +kernel

private def box17503_14_gram2053_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run48.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a280928082403240843043104210))).map Grid.toRows)
private def box17503_14_gram2053_run56 : Option (Grid 11) := box17503_14_gram2053_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run56_eq : (box17503_14_gram2053_run48.bind (run row17503Orientation.signs 8 0xa041a031a32121a0a2903290a980a280928082403240843043104210)) = box17503_14_gram2053_run56 := by decide +kernel

private def box17503_14_gram2053_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2053_run56.bind (run row17503Orientation.signs 6 0xa041a031a32121a0a2903290))).map Grid.toRows)
private def box17503_14_gram2053_run64 : Option (Grid 11) := box17503_14_gram2053_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2053_run64_eq : (box17503_14_gram2053_run56.bind (run row17503Orientation.signs 6 0xa041a031a32121a0a2903290)) = box17503_14_gram2053_run64 := by decide +kernel

private theorem box17503_14_gram2053_run : box17503_14_gram2052_left.bind (run row17503Orientation.signs 70 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_14_gram2053_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_14_gram2053_run0_eq (run_from_eq row17503Orientation.signs 8 54 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a8 box17503_14_gram2053_run8_eq (run_from_eq row17503Orientation.signs 8 46 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a1 box17503_14_gram2053_run16_eq (run_from_eq row17503Orientation.signs 8 38 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a091809130 box17503_14_gram2053_run24_eq (run_from_eq row17503Orientation.signs 8 30 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285 box17503_14_gram2053_run32_eq (run_from_eq row17503Orientation.signs 8 22 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a041 box17503_14_gram2053_run40_eq (run_from_eq row17503Orientation.signs 8 14 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043 box17503_14_gram2053_run48_eq (run_from_eq row17503Orientation.signs 8 6 0xa041a031a32121a0a2903290a980a280928082403240843043104210 box17503_14_gram2053_run56_eq (box17503_14_gram2053_run64_eq))))))))

def box17503_14_gram2053 : Tree 11 := .close 70 0xa041a031a32121a0a2903290a980a28092808240324084304310421082a993a8a298a098409882a5a9439043905292a150a14381a2514251a941a04121a084909180a31095a893a84098a285905292a1a251a941a04121a09180913095a8509840988295a9439043905254a192a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram2053_checked : box17503_14_gram2053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2052_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2053_run (by decide +kernel)

private def box17503_14_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2052_right.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2054_run0 : Option (Grid 11) := box17503_14_gram2054_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2054_run0_eq : (box17503_14_gram2052_right.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_14_gram2054_run0 := by decide +kernel

private def box17503_14_gram2054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2054_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2054_run8 : Option (Grid 11) := box17503_14_gram2054_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2054_run8_eq : (box17503_14_gram2054_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a8)) = box17503_14_gram2054_run8 := by decide +kernel

private def box17503_14_gram2054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2054_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943))).map Grid.toRows)
private def box17503_14_gram2054_run16 : Option (Grid 11) := box17503_14_gram2054_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2054_run16_eq : (box17503_14_gram2054_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a04121a0a0984098a943)) = box17503_14_gram2054_run16 := by decide +kernel

private def box17503_14_gram2054_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2054_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_14_gram2054_run24 : Option (Grid 11) := box17503_14_gram2054_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2054_run24_eq : (box17503_14_gram2054_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_14_gram2054_run24 := by decide +kernel

private theorem box17503_14_gram2054_run : box17503_14_gram2052_right.bind (run row17503Orientation.signs 26 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_14_gram2054_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_14_gram2054_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a8 box17503_14_gram2054_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a150a1a251a04121a0a0984098a943 box17503_14_gram2054_run16_eq (box17503_14_gram2054_run24_eq)))

def box17503_14_gram2054 : Tree 11 := .close 26 0x8094905292a150a1a251a04121a0a0984098a943905292a1a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram2054_checked : box17503_14_gram2054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2052_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2054_run (by decide +kernel)

def box17503_14_gram2052 : Tree 11 := .split 12 0x93a8a9434381503193a853a851a891a451a4a94384a1a381 8 10 (-46561892958370) box17503_14_gram2053 box17503_14_gram2054
private theorem box17503_14_gram2052_checked : box17503_14_gram2052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2048_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2052_run box17503_14_gram2052_left_eq box17503_14_gram2052_right_eq box17503_14_gram2053_checked box17503_14_gram2054_checked

def box17503_14_gram2048 : Tree 11 := .split 11 0x954393a854a14381a94153a891a851a884a1a3818031 1 10 (132860030457040) box17503_14_gram2049 box17503_14_gram2052
private theorem box17503_14_gram2048_checked : box17503_14_gram2048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2040_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2048_run box17503_14_gram2048_left_eq box17503_14_gram2048_right_eq box17503_14_gram2049_checked box17503_14_gram2052_checked

def box17503_14_gram2040 : Tree 11 := .split 3 0x9031938191a8 1 8 (188687280159868) box17503_14_gram2041 box17503_14_gram2048
private theorem box17503_14_gram2040_checked : box17503_14_gram2040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2039_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2040_run box17503_14_gram2040_left_eq box17503_14_gram2040_right_eq box17503_14_gram2041_checked box17503_14_gram2048_checked

private theorem box17503_14_gram2055_run : box17503_14_gram2039_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2039_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2039_right

private def box17503_14_gram2055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2039_right 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2055_left : Option (Grid 11) := box17503_14_gram2055_leftRows.map Grid.ofRows
private theorem box17503_14_gram2055_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2039_right 0 0 1 8 (188687280159868) false = box17503_14_gram2055_left := by decide +kernel

private def box17503_14_gram2055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2039_right 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2055_right : Option (Grid 11) := box17503_14_gram2055_rightRows.map Grid.ofRows
private theorem box17503_14_gram2055_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2039_right 0 0 1 8 (188687280159868) true = box17503_14_gram2055_right := by decide +kernel

private def box17503_14_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2055_left.bind (run row17503Orientation.signs 5 0x93819031918393818031))).map Grid.toRows)
private def box17503_14_gram2056_run0 : Option (Grid 11) := box17503_14_gram2056_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2056_run0_eq : (box17503_14_gram2055_left.bind (run row17503Orientation.signs 5 0x93819031918393818031)) = box17503_14_gram2056_run0 := by decide +kernel

private theorem box17503_14_gram2056_run : box17503_14_gram2055_left.bind (run row17503Orientation.signs 5 0x93819031918393818031) = box17503_14_gram2056_run0 :=
  box17503_14_gram2056_run0_eq

private def box17503_14_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2056_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2056_left : Option (Grid 11) := box17503_14_gram2056_leftRows.map Grid.ofRows
private theorem box17503_14_gram2056_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2056_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2056_left := by decide +kernel

private def box17503_14_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2056_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2056_right : Option (Grid 11) := box17503_14_gram2056_rightRows.map Grid.ofRows
private theorem box17503_14_gram2056_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2056_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2056_right := by decide +kernel

private def box17503_14_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2056_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419184918384a1a381))).map Grid.toRows)
private def box17503_14_gram2057_run0 : Option (Grid 11) := box17503_14_gram2057_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2057_run0_eq : (box17503_14_gram2056_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419184918384a1a381)) = box17503_14_gram2057_run0 := by decide +kernel

private def box17503_14_gram2057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2057_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8))).map Grid.toRows)
private def box17503_14_gram2057_run8 : Option (Grid 11) := box17503_14_gram2057_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2057_run8_eq : (box17503_14_gram2057_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8)) = box17503_14_gram2057_run8 := by decide +kernel

private theorem box17503_14_gram2057_run : box17503_14_gram2056_left.bind (run row17503Orientation.signs 12 0x93a8a941918393a8a941918393a8a9419184918384a1a381) = box17503_14_gram2057_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a941918393a8a941918393a8a9419184918384a1a381 box17503_14_gram2057_run0_eq (box17503_14_gram2057_run8_eq)

private def box17503_14_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2057_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2057_left : Option (Grid 11) := box17503_14_gram2057_leftRows.map Grid.ofRows
private theorem box17503_14_gram2057_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2057_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram2057_left := by decide +kernel

private def box17503_14_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2057_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2057_right : Option (Grid 11) := box17503_14_gram2057_rightRows.map Grid.ofRows
private theorem box17503_14_gram2057_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2057_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram2057_right := by decide +kernel

private def box17503_14_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2057_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2058_run0 : Option (Grid 11) := box17503_14_gram2058_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2058_run0_eq : (box17503_14_gram2057_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081)) = box17503_14_gram2058_run0 := by decide +kernel

private def box17503_14_gram2058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2058_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8))).map Grid.toRows)
private def box17503_14_gram2058_run8 : Option (Grid 11) := box17503_14_gram2058_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2058_run8_eq : (box17503_14_gram2058_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8)) = box17503_14_gram2058_run8 := by decide +kernel

private def box17503_14_gram2058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2058_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a891839543))).map Grid.toRows)
private def box17503_14_gram2058_run16 : Option (Grid 11) := box17503_14_gram2058_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2058_run16_eq : (box17503_14_gram2058_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a891839543)) = box17503_14_gram2058_run16 := by decide +kernel

private def box17503_14_gram2058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2058_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8))).map Grid.toRows)
private def box17503_14_gram2058_run24 : Option (Grid 11) := box17503_14_gram2058_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2058_run24_eq : (box17503_14_gram2058_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a14381a041849095a893a890a8)) = box17503_14_gram2058_run24 := by decide +kernel

private def box17503_14_gram2058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2058_run24.bind (run row17503Orientation.signs 3 0x908440939052))).map Grid.toRows)
private def box17503_14_gram2058_run32 : Option (Grid 11) := box17503_14_gram2058_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2058_run32_eq : (box17503_14_gram2058_run24.bind (run row17503Orientation.signs 3 0x908440939052)) = box17503_14_gram2058_run32 := by decide +kernel

private theorem box17503_14_gram2058_run : box17503_14_gram2057_left.bind (run row17503Orientation.signs 35 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081) = box17503_14_gram2058_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081 box17503_14_gram2058_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8 box17503_14_gram2058_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a891839543 box17503_14_gram2058_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90844093905250a140a14381a041849095a893a890a8 box17503_14_gram2058_run24_eq (box17503_14_gram2058_run32_eq))))

def box17503_14_gram2058 : Tree 11 := .close 35 0x90844093905250a140a14381a041849095a893a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081
private theorem box17503_14_gram2058_checked : box17503_14_gram2058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2057_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2058_run (by decide +kernel)

private def box17503_14_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2057_right.bind (run row17503Orientation.signs 8 0x4098906260727296928582a097a8954354a14381a251a941215053a851a870a850a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2059_run0 : Option (Grid 11) := box17503_14_gram2059_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2059_run0_eq : (box17503_14_gram2057_right.bind (run row17503Orientation.signs 8 0x4098906260727296928582a097a8954354a14381a251a941215053a851a870a850a8918487a384a140a1a381a081)) = box17503_14_gram2059_run0 := by decide +kernel

private def box17503_14_gram2059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2059_run0.bind (run row17503Orientation.signs 8 0x4098906260727296928582a097a8954354a14381a251a941215053a851a8))).map Grid.toRows)
private def box17503_14_gram2059_run8 : Option (Grid 11) := box17503_14_gram2059_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2059_run8_eq : (box17503_14_gram2059_run0.bind (run row17503Orientation.signs 8 0x4098906260727296928582a097a8954354a14381a251a941215053a851a8)) = box17503_14_gram2059_run8 := by decide +kernel

private def box17503_14_gram2059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2059_run8.bind (run row17503Orientation.signs 7 0x4098906260727296928582a097a8))).map Grid.toRows)
private def box17503_14_gram2059_run16 : Option (Grid 11) := box17503_14_gram2059_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2059_run16_eq : (box17503_14_gram2059_run8.bind (run row17503Orientation.signs 7 0x4098906260727296928582a097a8)) = box17503_14_gram2059_run16 := by decide +kernel

private theorem box17503_14_gram2059_run : box17503_14_gram2057_right.bind (run row17503Orientation.signs 23 0x4098906260727296928582a097a8954354a14381a251a941215053a851a870a850a8918487a384a140a1a381a081) = box17503_14_gram2059_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098906260727296928582a097a8954354a14381a251a941215053a851a870a850a8918487a384a140a1a381a081 box17503_14_gram2059_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098906260727296928582a097a8954354a14381a251a941215053a851a8 box17503_14_gram2059_run8_eq (box17503_14_gram2059_run16_eq))

def box17503_14_gram2059 : Tree 11 := .close 23 0x4098906260727296928582a097a8954354a14381a251a941215053a851a870a850a8918487a384a140a1a381a081
private theorem box17503_14_gram2059_checked : box17503_14_gram2059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2057_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2059_run (by decide +kernel)

def box17503_14_gram2057 : Tree 11 := .split 12 0x93a8a941918393a8a941918393a8a9419184918384a1a381 8 10 (-34233587601417) box17503_14_gram2058 box17503_14_gram2059
private theorem box17503_14_gram2057_checked : box17503_14_gram2057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2056_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2057_run box17503_14_gram2057_left_eq box17503_14_gram2057_right_eq box17503_14_gram2058_checked box17503_14_gram2059_checked

private def box17503_14_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2056_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8918484a1a381a941))).map Grid.toRows)
private def box17503_14_gram2060_run0 : Option (Grid 11) := box17503_14_gram2060_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2060_run0_eq : (box17503_14_gram2056_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8918484a1a381a941)) = box17503_14_gram2060_run0 := by decide +kernel

private def box17503_14_gram2060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2060_run0.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_14_gram2060_run8 : Option (Grid 11) := box17503_14_gram2060_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2060_run8_eq : (box17503_14_gram2060_run0.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_14_gram2060_run8 := by decide +kernel

private theorem box17503_14_gram2060_run : box17503_14_gram2056_right.bind (run row17503Orientation.signs 11 0x93a8a941918393a8a941918393a8918484a1a381a941) = box17503_14_gram2060_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a8a941918393a8918484a1a381a941 box17503_14_gram2060_run0_eq (box17503_14_gram2060_run8_eq)

private def box17503_14_gram2060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2060_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2060_left : Option (Grid 11) := box17503_14_gram2060_leftRows.map Grid.ofRows
private theorem box17503_14_gram2060_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2060_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram2060_left := by decide +kernel

private def box17503_14_gram2060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2060_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2060_right : Option (Grid 11) := box17503_14_gram2060_rightRows.map Grid.ofRows
private theorem box17503_14_gram2060_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2060_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram2060_right := by decide +kernel

private def box17503_14_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2060_left.bind (run row17503Orientation.signs 8 0x8490905295a8a943954354a192a14381a25153a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2061_run0 : Option (Grid 11) := box17503_14_gram2061_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2061_run0_eq : (box17503_14_gram2060_left.bind (run row17503Orientation.signs 8 0x8490905295a8a943954354a192a14381a25153a851a850a8918484a140a1a381a081)) = box17503_14_gram2061_run0 := by decide +kernel

private def box17503_14_gram2061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2061_run0.bind (run row17503Orientation.signs 8 0x8490905295a8a943954354a192a14381a251))).map Grid.toRows)
private def box17503_14_gram2061_run8 : Option (Grid 11) := box17503_14_gram2061_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2061_run8_eq : (box17503_14_gram2061_run0.bind (run row17503Orientation.signs 8 0x8490905295a8a943954354a192a14381a251)) = box17503_14_gram2061_run8 := by decide +kernel

private def box17503_14_gram2061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2061_run8.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_14_gram2061_run16 : Option (Grid 11) := box17503_14_gram2061_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2061_run16_eq : (box17503_14_gram2061_run8.bind (run row17503Orientation.signs 1 0x8490)) = box17503_14_gram2061_run16 := by decide +kernel

private theorem box17503_14_gram2061_run : box17503_14_gram2060_left.bind (run row17503Orientation.signs 17 0x8490905295a8a943954354a192a14381a25153a851a850a8918484a140a1a381a081) = box17503_14_gram2061_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8490905295a8a943954354a192a14381a25153a851a850a8918484a140a1a381a081 box17503_14_gram2061_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8490905295a8a943954354a192a14381a251 box17503_14_gram2061_run8_eq (box17503_14_gram2061_run16_eq))

def box17503_14_gram2061 : Tree 11 := .close 17 0x8490905295a8a943954354a192a14381a25153a851a850a8918484a140a1a381a081
private theorem box17503_14_gram2061_checked : box17503_14_gram2061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2060_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2061_run (by decide +kernel)

private def box17503_14_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2060_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2062_run0 : Option (Grid 11) := box17503_14_gram2062_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2062_run0_eq : (box17503_14_gram2060_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a1a381a081)) = box17503_14_gram2062_run0 := by decide +kernel

private def box17503_14_gram2062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2062_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a8))).map Grid.toRows)
private def box17503_14_gram2062_run8 : Option (Grid 11) := box17503_14_gram2062_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2062_run8_eq : (box17503_14_gram2062_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a8)) = box17503_14_gram2062_run8 := by decide +kernel

private def box17503_14_gram2062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2062_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183))).map Grid.toRows)
private def box17503_14_gram2062_run16 : Option (Grid 11) := box17503_14_gram2062_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2062_run16_eq : (box17503_14_gram2062_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183)) = box17503_14_gram2062_run16 := by decide +kernel

private def box17503_14_gram2062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2062_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a8))).map Grid.toRows)
private def box17503_14_gram2062_run24 : Option (Grid 11) := box17503_14_gram2062_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2062_run24_eq : (box17503_14_gram2062_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913093a8)) = box17503_14_gram2062_run24 := by decide +kernel

private def box17503_14_gram2062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2062_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2062_run32 : Option (Grid 11) := box17503_14_gram2062_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2062_run32_eq : (box17503_14_gram2062_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2062_run32 := by decide +kernel

private theorem box17503_14_gram2062_run : box17503_14_gram2060_right.bind (run row17503Orientation.signs 33 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a1a381a081) = box17503_14_gram2062_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a1a381a081 box17503_14_gram2062_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a8 box17503_14_gram2062_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183 box17503_14_gram2062_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905290a150a1a941a041a9809180913093a8 box17503_14_gram2062_run24_eq (box17503_14_gram2062_run32_eq))))

def box17503_14_gram2062 : Tree 11 := .close 33 0x905290a150a1a941a041a9809180913093a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a1a381a081
private theorem box17503_14_gram2062_checked : box17503_14_gram2062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2060_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2062_run (by decide +kernel)

def box17503_14_gram2060 : Tree 11 := .split 11 0x93a8a941918393a8a941918393a8918484a1a381a941 8 10 (-34233587601417) box17503_14_gram2061 box17503_14_gram2062
private theorem box17503_14_gram2060_checked : box17503_14_gram2060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2056_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2060_run box17503_14_gram2060_left_eq box17503_14_gram2060_right_eq box17503_14_gram2061_checked box17503_14_gram2062_checked

def box17503_14_gram2056 : Tree 11 := .split 5 0x93819031918393818031 1 10 (132860030457040) box17503_14_gram2057 box17503_14_gram2060
private theorem box17503_14_gram2056_checked : box17503_14_gram2056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2055_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2056_run box17503_14_gram2056_left_eq box17503_14_gram2056_right_eq box17503_14_gram2057_checked box17503_14_gram2060_checked

private def box17503_14_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2055_right.bind (run row17503Orientation.signs 7 0x9183938190a4918340a1a0818031))).map Grid.toRows)
private def box17503_14_gram2063_run0 : Option (Grid 11) := box17503_14_gram2063_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2063_run0_eq : (box17503_14_gram2055_right.bind (run row17503Orientation.signs 7 0x9183938190a4918340a1a0818031)) = box17503_14_gram2063_run0 := by decide +kernel

private theorem box17503_14_gram2063_run : box17503_14_gram2055_right.bind (run row17503Orientation.signs 7 0x9183938190a4918340a1a0818031) = box17503_14_gram2063_run0 :=
  box17503_14_gram2063_run0_eq

private def box17503_14_gram2063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2063_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2063_left : Option (Grid 11) := box17503_14_gram2063_leftRows.map Grid.ofRows
private theorem box17503_14_gram2063_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2063_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2063_left := by decide +kernel

private def box17503_14_gram2063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2063_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2063_right : Option (Grid 11) := box17503_14_gram2063_rightRows.map Grid.ofRows
private theorem box17503_14_gram2063_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2063_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2063_right := by decide +kernel

private def box17503_14_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2063_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_14_gram2064_run0 : Option (Grid 11) := box17503_14_gram2064_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2064_run0_eq : (box17503_14_gram2063_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941)) = box17503_14_gram2064_run0 := by decide +kernel

private def box17503_14_gram2064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2064_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918354a1))).map Grid.toRows)
private def box17503_14_gram2064_run8 : Option (Grid 11) := box17503_14_gram2064_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2064_run8_eq : (box17503_14_gram2064_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918354a1)) = box17503_14_gram2064_run8 := by decide +kernel

private theorem box17503_14_gram2064_run : box17503_14_gram2063_left.bind (run row17503Orientation.signs 16 0x918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941) = box17503_14_gram2064_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941 box17503_14_gram2064_run0_eq (box17503_14_gram2064_run8_eq)

private def box17503_14_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2064_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2064_left : Option (Grid 11) := box17503_14_gram2064_leftRows.map Grid.ofRows
private theorem box17503_14_gram2064_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2064_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram2064_left := by decide +kernel

private def box17503_14_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2064_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2064_right : Option (Grid 11) := box17503_14_gram2064_rightRows.map Grid.ofRows
private theorem box17503_14_gram2064_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2064_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram2064_right := by decide +kernel

private def box17503_14_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2064_left.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a890a850a8954340a1a081a941))).map Grid.toRows)
private def box17503_14_gram2065_run0 : Option (Grid 11) := box17503_14_gram2065_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2065_run0_eq : (box17503_14_gram2064_left.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a890a850a8954340a1a081a941)) = box17503_14_gram2065_run0 := by decide +kernel

private def box17503_14_gram2065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2065_run0.bind (run row17503Orientation.signs 5 0xa8418490905292a1a251))).map Grid.toRows)
private def box17503_14_gram2065_run8 : Option (Grid 11) := box17503_14_gram2065_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2065_run8_eq : (box17503_14_gram2065_run0.bind (run row17503Orientation.signs 5 0xa8418490905292a1a251)) = box17503_14_gram2065_run8 := by decide +kernel

private theorem box17503_14_gram2065_run : box17503_14_gram2064_left.bind (run row17503Orientation.signs 13 0xa8418490905292a1a251215095a890a850a8954340a1a081a941) = box17503_14_gram2065_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa8418490905292a1a251215095a890a850a8954340a1a081a941 box17503_14_gram2065_run0_eq (box17503_14_gram2065_run8_eq)

def box17503_14_gram2065 : Tree 11 := .close 13 0xa8418490905292a1a251215095a890a850a8954340a1a081a941
private theorem box17503_14_gram2065_checked : box17503_14_gram2065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2064_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2065_run (by decide +kernel)

private def box17503_14_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2064_right.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a1a251a94151a890a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram2066_run0 : Option (Grid 11) := box17503_14_gram2066_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2066_run0_eq : (box17503_14_gram2064_right.bind (run row17503Orientation.signs 8 0x8490905295a8954354a192a1a251a94151a890a850a8918484a140a1a081)) = box17503_14_gram2066_run0 := by decide +kernel

private def box17503_14_gram2066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2066_run0.bind (run row17503Orientation.signs 7 0x8490905295a8954354a192a1a251))).map Grid.toRows)
private def box17503_14_gram2066_run8 : Option (Grid 11) := box17503_14_gram2066_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2066_run8_eq : (box17503_14_gram2066_run0.bind (run row17503Orientation.signs 7 0x8490905295a8954354a192a1a251)) = box17503_14_gram2066_run8 := by decide +kernel

private theorem box17503_14_gram2066_run : box17503_14_gram2064_right.bind (run row17503Orientation.signs 15 0x8490905295a8954354a192a1a251a94151a890a850a8918484a140a1a081) = box17503_14_gram2066_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8490905295a8954354a192a1a251a94151a890a850a8918484a140a1a081 box17503_14_gram2066_run0_eq (box17503_14_gram2066_run8_eq)

def box17503_14_gram2066 : Tree 11 := .close 15 0x8490905295a8954354a192a1a251a94151a890a850a8918484a140a1a081
private theorem box17503_14_gram2066_checked : box17503_14_gram2066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2064_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2066_run (by decide +kernel)

def box17503_14_gram2064 : Tree 11 := .split 16 0x918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941 8 10 (-34233587601417) box17503_14_gram2065 box17503_14_gram2066
private theorem box17503_14_gram2064_checked : box17503_14_gram2064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2063_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2064_run box17503_14_gram2064_left_eq box17503_14_gram2064_right_eq box17503_14_gram2065_checked box17503_14_gram2066_checked

private def box17503_14_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2063_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a890a851a484a1a381a941))).map Grid.toRows)
private def box17503_14_gram2067_run0 : Option (Grid 11) := box17503_14_gram2067_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2067_run0_eq : (box17503_14_gram2063_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a890a851a484a1a381a941)) = box17503_14_gram2067_run0 := by decide +kernel

private def box17503_14_gram2067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2067_run0.bind (run row17503Orientation.signs 5 0x93a8a943954354a14381))).map Grid.toRows)
private def box17503_14_gram2067_run8 : Option (Grid 11) := box17503_14_gram2067_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2067_run8_eq : (box17503_14_gram2067_run0.bind (run row17503Orientation.signs 5 0x93a8a943954354a14381)) = box17503_14_gram2067_run8 := by decide +kernel

private theorem box17503_14_gram2067_run : box17503_14_gram2063_right.bind (run row17503Orientation.signs 13 0x93a8a943954354a1438193a853a851a890a851a484a1a381a941) = box17503_14_gram2067_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a943954354a1438193a853a851a890a851a484a1a381a941 box17503_14_gram2067_run0_eq (box17503_14_gram2067_run8_eq)

private def box17503_14_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2067_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2067_left : Option (Grid 11) := box17503_14_gram2067_leftRows.map Grid.ofRows
private theorem box17503_14_gram2067_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2067_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram2067_left := by decide +kernel

private def box17503_14_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2067_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2067_right : Option (Grid 11) := box17503_14_gram2067_rightRows.map Grid.ofRows
private theorem box17503_14_gram2067_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2067_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram2067_right := by decide +kernel

private def box17503_14_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2067_left.bind (run row17503Orientation.signs 8 0xa8418490905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2068_run0 : Option (Grid 11) := box17503_14_gram2068_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2068_run0_eq : (box17503_14_gram2067_left.bind (run row17503Orientation.signs 8 0xa8418490905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2068_run0 := by decide +kernel

private def box17503_14_gram2068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2068_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a2515031215095a853a8))).map Grid.toRows)
private def box17503_14_gram2068_run8 : Option (Grid 11) := box17503_14_gram2068_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2068_run8_eq : (box17503_14_gram2068_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a2515031215095a853a8)) = box17503_14_gram2068_run8 := by decide +kernel

private def box17503_14_gram2068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2068_run8.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_14_gram2068_run16 : Option (Grid 11) := box17503_14_gram2068_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2068_run16_eq : (box17503_14_gram2068_run8.bind (run row17503Orientation.signs 1 0xa841)) = box17503_14_gram2068_run16 := by decide +kernel

private theorem box17503_14_gram2068_run : box17503_14_gram2067_left.bind (run row17503Orientation.signs 17 0xa8418490905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081) = box17503_14_gram2068_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa8418490905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081 box17503_14_gram2068_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa8418490905292a1a2515031215095a853a8 box17503_14_gram2068_run8_eq (box17503_14_gram2068_run16_eq))

def box17503_14_gram2068 : Tree 11 := .close 17 0xa8418490905292a1a2515031215095a853a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2068_checked : box17503_14_gram2068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2067_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2068_run (by decide +kernel)

private def box17503_14_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2067_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2069_run0 : Option (Grid 11) := box17503_14_gram2069_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2069_run0_eq : (box17503_14_gram2067_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a850a8a94384a140a1a381a081)) = box17503_14_gram2069_run0 := by decide +kernel

private def box17503_14_gram2069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2069_run0.bind (run row17503Orientation.signs 4 0x8490905292a1a251))).map Grid.toRows)
private def box17503_14_gram2069_run8 : Option (Grid 11) := box17503_14_gram2069_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2069_run8_eq : (box17503_14_gram2069_run0.bind (run row17503Orientation.signs 4 0x8490905292a1a251)) = box17503_14_gram2069_run8 := by decide +kernel

private theorem box17503_14_gram2069_run : box17503_14_gram2067_right.bind (run row17503Orientation.signs 12 0x8490905292a1a251215095a850a8a94384a140a1a381a081) = box17503_14_gram2069_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8490905292a1a251215095a850a8a94384a140a1a381a081 box17503_14_gram2069_run0_eq (box17503_14_gram2069_run8_eq)

def box17503_14_gram2069 : Tree 11 := .close 12 0x8490905292a1a251215095a850a8a94384a140a1a381a081
private theorem box17503_14_gram2069_checked : box17503_14_gram2069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2067_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2069_run (by decide +kernel)

def box17503_14_gram2067 : Tree 11 := .split 13 0x93a8a943954354a1438193a853a851a890a851a484a1a381a941 8 10 (-34233587601417) box17503_14_gram2068 box17503_14_gram2069
private theorem box17503_14_gram2067_checked : box17503_14_gram2067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2063_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2067_run box17503_14_gram2067_left_eq box17503_14_gram2067_right_eq box17503_14_gram2068_checked box17503_14_gram2069_checked

def box17503_14_gram2063 : Tree 11 := .split 7 0x9183938190a4918340a1a0818031 1 10 (132860030457040) box17503_14_gram2064 box17503_14_gram2067
private theorem box17503_14_gram2063_checked : box17503_14_gram2063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2055_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2063_run box17503_14_gram2063_left_eq box17503_14_gram2063_right_eq box17503_14_gram2064_checked box17503_14_gram2067_checked

def box17503_14_gram2055 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram2056 box17503_14_gram2063
private theorem box17503_14_gram2055_checked : box17503_14_gram2055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2039_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2055_run box17503_14_gram2055_left_eq box17503_14_gram2055_right_eq box17503_14_gram2056_checked box17503_14_gram2063_checked

def box17503_14_gram2039 : Tree 11 := .split 0 0x0 8 10 (-40397740279893) box17503_14_gram2040 box17503_14_gram2055
theorem box17503_14_gram2039_checked : box17503_14_gram2039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2038_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2039_run box17503_14_gram2039_left_eq box17503_14_gram2039_right_eq box17503_14_gram2040_checked box17503_14_gram2055_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

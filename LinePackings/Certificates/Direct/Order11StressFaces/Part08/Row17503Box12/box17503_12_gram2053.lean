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
private theorem box17503_12_gram2053_run : box17503_12_gram2027_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram2027_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram2027_right

private def box17503_12_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram2053_left : Option (Grid 11) := box17503_12_gram2053_leftRows.map Grid.ofRows
private theorem box17503_12_gram2053_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_right 0 0 1 8 (127412003606019) false = box17503_12_gram2053_left := by decide +kernel

private def box17503_12_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram2053_right : Option (Grid 11) := box17503_12_gram2053_rightRows.map Grid.ofRows
private theorem box17503_12_gram2053_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_right 0 0 1 8 (127412003606019) true = box17503_12_gram2053_right := by decide +kernel

private def box17503_12_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2053_left.bind (run row17503Orientation.signs 8 0x40314310918493814381904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram2054_run0 : Option (Grid 11) := box17503_12_gram2054_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2054_run0_eq : (box17503_12_gram2053_left.bind (run row17503Orientation.signs 8 0x40314310918493814381904184a0918484a140a1a0818031)) = box17503_12_gram2054_run0 := by decide +kernel

private def box17503_12_gram2054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2054_run0.bind (run row17503Orientation.signs 4 0x4031431091849381))).map Grid.toRows)
private def box17503_12_gram2054_run8 : Option (Grid 11) := box17503_12_gram2054_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2054_run8_eq : (box17503_12_gram2054_run0.bind (run row17503Orientation.signs 4 0x4031431091849381)) = box17503_12_gram2054_run8 := by decide +kernel

private theorem box17503_12_gram2054_run : box17503_12_gram2053_left.bind (run row17503Orientation.signs 12 0x40314310918493814381904184a0918484a140a1a0818031) = box17503_12_gram2054_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x40314310918493814381904184a0918484a140a1a0818031 box17503_12_gram2054_run0_eq (box17503_12_gram2054_run8_eq)

private def box17503_12_gram2054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2054_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2054_left : Option (Grid 11) := box17503_12_gram2054_leftRows.map Grid.ofRows
private theorem box17503_12_gram2054_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2054_run8 0 0 1 10 (187378836967208) false = box17503_12_gram2054_left := by decide +kernel

private def box17503_12_gram2054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2054_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2054_right : Option (Grid 11) := box17503_12_gram2054_rightRows.map Grid.ofRows
private theorem box17503_12_gram2054_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2054_run8 0 0 1 10 (187378836967208) true = box17503_12_gram2054_right := by decide +kernel

private def box17503_12_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2054_left.bind (run row17503Orientation.signs 8 0x50a4403154a0438184a0431050a840a1a081a941))).map Grid.toRows)
private def box17503_12_gram2055_run0 : Option (Grid 11) := box17503_12_gram2055_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2055_run0_eq : (box17503_12_gram2054_left.bind (run row17503Orientation.signs 8 0x50a4403154a0438184a0431050a840a1a081a941)) = box17503_12_gram2055_run0 := by decide +kernel

private def box17503_12_gram2055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2055_run0.bind (run row17503Orientation.signs 2 0x50a44031))).map Grid.toRows)
private def box17503_12_gram2055_run8 : Option (Grid 11) := box17503_12_gram2055_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2055_run8_eq : (box17503_12_gram2055_run0.bind (run row17503Orientation.signs 2 0x50a44031)) = box17503_12_gram2055_run8 := by decide +kernel

private theorem box17503_12_gram2055_run : box17503_12_gram2054_left.bind (run row17503Orientation.signs 10 0x50a4403154a0438184a0431050a840a1a081a941) = box17503_12_gram2055_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x50a4403154a0438184a0431050a840a1a081a941 box17503_12_gram2055_run0_eq (box17503_12_gram2055_run8_eq)

private def box17503_12_gram2055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2055_run8 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2055_left : Option (Grid 11) := box17503_12_gram2055_leftRows.map Grid.ofRows
private theorem box17503_12_gram2055_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2055_run8 0 0 8 10 (-13398837472053) false = box17503_12_gram2055_left := by decide +kernel

private def box17503_12_gram2055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2055_run8 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2055_right : Option (Grid 11) := box17503_12_gram2055_rightRows.map Grid.ofRows
private theorem box17503_12_gram2055_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2055_run8 0 0 8 10 (-13398837472053) true = box17503_12_gram2055_right := by decide +kernel

private def box17503_12_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2055_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25095a893a890a850a89184a943a3414310))).map Grid.toRows)
private def box17503_12_gram2056_run0 : Option (Grid 11) := box17503_12_gram2056_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2056_run0_eq : (box17503_12_gram2055_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25095a893a890a850a89184a943a3414310)) = box17503_12_gram2056_run0 := by decide +kernel

private def box17503_12_gram2056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2056_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a250))).map Grid.toRows)
private def box17503_12_gram2056_run8 : Option (Grid 11) := box17503_12_gram2056_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2056_run8_eq : (box17503_12_gram2056_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a250)) = box17503_12_gram2056_run8 := by decide +kernel

private theorem box17503_12_gram2056_run : box17503_12_gram2055_left.bind (run row17503Orientation.signs 14 0x9052923132a021a09580a25095a893a890a850a89184a943a3414310) = box17503_12_gram2056_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052923132a021a09580a25095a893a890a850a89184a943a3414310 box17503_12_gram2056_run0_eq (box17503_12_gram2056_run8_eq)

def box17503_12_gram2056 : Tree 11 := .close 14 0x9052923132a021a09580a25095a893a890a850a89184a943a3414310
private theorem box17503_12_gram2056_checked : box17503_12_gram2056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2055_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2056_run (by decide +kernel)

private def box17503_12_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2055_right.bind (run row17503Orientation.signs 8 0x90626032923132a0a250a31093a891a890a850a8a28550a4a9434381a081a341403184a054a04310))).map Grid.toRows)
private def box17503_12_gram2057_run0 : Option (Grid 11) := box17503_12_gram2057_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2057_run0_eq : (box17503_12_gram2055_right.bind (run row17503Orientation.signs 8 0x90626032923132a0a250a31093a891a890a850a8a28550a4a9434381a081a341403184a054a04310)) = box17503_12_gram2057_run0 := by decide +kernel

private def box17503_12_gram2057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2057_run0.bind (run row17503Orientation.signs 8 0x90626032923132a0a250a31093a891a890a850a8a28550a4))).map Grid.toRows)
private def box17503_12_gram2057_run8 : Option (Grid 11) := box17503_12_gram2057_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2057_run8_eq : (box17503_12_gram2057_run0.bind (run row17503Orientation.signs 8 0x90626032923132a0a250a31093a891a890a850a8a28550a4)) = box17503_12_gram2057_run8 := by decide +kernel

private def box17503_12_gram2057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2057_run8.bind (run row17503Orientation.signs 4 0x90626032923132a0))).map Grid.toRows)
private def box17503_12_gram2057_run16 : Option (Grid 11) := box17503_12_gram2057_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2057_run16_eq : (box17503_12_gram2057_run8.bind (run row17503Orientation.signs 4 0x90626032923132a0)) = box17503_12_gram2057_run16 := by decide +kernel

private theorem box17503_12_gram2057_run : box17503_12_gram2055_right.bind (run row17503Orientation.signs 20 0x90626032923132a0a250a31093a891a890a850a8a28550a4a9434381a081a341403184a054a04310) = box17503_12_gram2057_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90626032923132a0a250a31093a891a890a850a8a28550a4a9434381a081a341403184a054a04310 box17503_12_gram2057_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90626032923132a0a250a31093a891a890a850a8a28550a4 box17503_12_gram2057_run8_eq (box17503_12_gram2057_run16_eq))

def box17503_12_gram2057 : Tree 11 := .close 20 0x90626032923132a0a250a31093a891a890a850a8a28550a4a9434381a081a341403184a054a04310
private theorem box17503_12_gram2057_checked : box17503_12_gram2057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2055_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2057_run (by decide +kernel)

def box17503_12_gram2055 : Tree 11 := .split 10 0x50a4403154a0438184a0431050a840a1a081a941 8 10 (-13398837472053) box17503_12_gram2056 box17503_12_gram2057
private theorem box17503_12_gram2055_checked : box17503_12_gram2055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2054_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2055_run box17503_12_gram2055_left_eq box17503_12_gram2055_right_eq box17503_12_gram2056_checked box17503_12_gram2057_checked

private def box17503_12_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2054_right.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a850a8a943a271a941a341a04140314310))).map Grid.toRows)
private def box17503_12_gram2058_run0 : Option (Grid 11) := box17503_12_gram2058_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2058_run0_eq : (box17503_12_gram2054_right.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a850a8a943a271a941a341a04140314310)) = box17503_12_gram2058_run0 := by decide +kernel

private def box17503_12_gram2058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2058_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a8))).map Grid.toRows)
private def box17503_12_gram2058_run8 : Option (Grid 11) := box17503_12_gram2058_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2058_run8_eq : (box17503_12_gram2058_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a8)) = box17503_12_gram2058_run8 := by decide +kernel

private def box17503_12_gram2058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2058_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a021304310))).map Grid.toRows)
private def box17503_12_gram2058_run16 : Option (Grid 11) := box17503_12_gram2058_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2058_run16_eq : (box17503_12_gram2058_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321091a890a821a551a4a293a94354a032a021304310)) = box17503_12_gram2058_run16 := by decide +kernel

private def box17503_12_gram2058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2058_run16.bind (run row17503Orientation.signs 7 0x9062603292312130321091a890a8))).map Grid.toRows)
private def box17503_12_gram2058_run24 : Option (Grid 11) := box17503_12_gram2058_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2058_run24_eq : (box17503_12_gram2058_run16.bind (run row17503Orientation.signs 7 0x9062603292312130321091a890a8)) = box17503_12_gram2058_run24 := by decide +kernel

private theorem box17503_12_gram2058_run : box17503_12_gram2054_right.bind (run row17503Orientation.signs 31 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a850a8a943a271a941a341a04140314310) = box17503_12_gram2058_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a850a8a943a271a941a341a04140314310 box17503_12_gram2058_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a8 box17503_12_gram2058_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9062603292312130321091a890a821a551a4a293a94354a032a021304310 box17503_12_gram2058_run16_eq (box17503_12_gram2058_run24_eq)))

def box17503_12_gram2058 : Tree 11 := .close 31 0x9062603292312130321091a890a821a551a4a293a94354a032a02130431093a8a293a943403132a0a310431093a850a8a943a271a941a341a04140314310
private theorem box17503_12_gram2058_checked : box17503_12_gram2058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2054_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2058_run (by decide +kernel)

def box17503_12_gram2054 : Tree 11 := .split 12 0x40314310918493814381904184a0918484a140a1a0818031 1 10 (187378836967208) box17503_12_gram2055 box17503_12_gram2058
private theorem box17503_12_gram2054_checked : box17503_12_gram2054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2053_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2054_run box17503_12_gram2054_left_eq box17503_12_gram2054_right_eq box17503_12_gram2055_checked box17503_12_gram2058_checked

private def box17503_12_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2053_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram2059_run0 : Option (Grid 11) := box17503_12_gram2059_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2059_run0_eq : (box17503_12_gram2053_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram2059_run0 := by decide +kernel

private theorem box17503_12_gram2059_run : box17503_12_gram2053_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram2059_run0 :=
  box17503_12_gram2059_run0_eq

private def box17503_12_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2059_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2059_left : Option (Grid 11) := box17503_12_gram2059_leftRows.map Grid.ofRows
private theorem box17503_12_gram2059_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2059_run0 0 0 1 10 (187378836967208) false = box17503_12_gram2059_left := by decide +kernel

private def box17503_12_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2059_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2059_right : Option (Grid 11) := box17503_12_gram2059_rightRows.map Grid.ofRows
private theorem box17503_12_gram2059_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2059_run0 0 0 1 10 (187378836967208) true = box17503_12_gram2059_right := by decide +kernel

private def box17503_12_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2059_left.bind (run row17503Orientation.signs 5 0x904151a4918484a1a081))).map Grid.toRows)
private def box17503_12_gram2060_run0 : Option (Grid 11) := box17503_12_gram2060_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2060_run0_eq : (box17503_12_gram2059_left.bind (run row17503Orientation.signs 5 0x904151a4918484a1a081)) = box17503_12_gram2060_run0 := by decide +kernel

private theorem box17503_12_gram2060_run : box17503_12_gram2059_left.bind (run row17503Orientation.signs 5 0x904151a4918484a1a081) = box17503_12_gram2060_run0 :=
  box17503_12_gram2060_run0_eq

private def box17503_12_gram2060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2060_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2060_left : Option (Grid 11) := box17503_12_gram2060_leftRows.map Grid.ofRows
private theorem box17503_12_gram2060_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2060_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2060_left := by decide +kernel

private def box17503_12_gram2060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2060_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2060_right : Option (Grid 11) := box17503_12_gram2060_rightRows.map Grid.ofRows
private theorem box17503_12_gram2060_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2060_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2060_right := by decide +kernel

private def box17503_12_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2060_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a454a151a8))).map Grid.toRows)
private def box17503_12_gram2061_run0 : Option (Grid 11) := box17503_12_gram2061_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2061_run0_eq : (box17503_12_gram2060_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a454a151a8)) = box17503_12_gram2061_run0 := by decide +kernel

private def box17503_12_gram2061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2061_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2061_run8 : Option (Grid 11) := box17503_12_gram2061_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2061_run8_eq : (box17503_12_gram2061_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram2061_run8 := by decide +kernel

private def box17503_12_gram2061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2061_run8.bind (run row17503Orientation.signs 5 0x32a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2061_run16 : Option (Grid 11) := box17503_12_gram2061_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2061_run16_eq : (box17503_12_gram2061_run8.bind (run row17503Orientation.signs 5 0x32a8a28582a0a28582a0)) = box17503_12_gram2061_run16 := by decide +kernel

private theorem box17503_12_gram2061_run : box17503_12_gram2060_left.bind (run row17503Orientation.signs 21 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a454a151a8) = box17503_12_gram2061_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a454a151a8 box17503_12_gram2061_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_12_gram2061_run8_eq (box17503_12_gram2061_run16_eq))

private def box17503_12_gram2061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2061_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2061_left : Option (Grid 11) := box17503_12_gram2061_leftRows.map Grid.ofRows
private theorem box17503_12_gram2061_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2061_run16 0 0 1 8 (139477666303064) false = box17503_12_gram2061_left := by decide +kernel

private def box17503_12_gram2061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2061_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2061_right : Option (Grid 11) := box17503_12_gram2061_rightRows.map Grid.ofRows
private theorem box17503_12_gram2061_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2061_run16 0 0 1 8 (139477666303064) true = box17503_12_gram2061_right := by decide +kernel

private def box17503_12_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2061_left.bind (run row17503Orientation.signs 8 0x80949052958092a890a8a28592a3a943a981938182a0431050a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2062_run0 : Option (Grid 11) := box17503_12_gram2062_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2062_run0_eq : (box17503_12_gram2061_left.bind (run row17503Orientation.signs 8 0x80949052958092a890a8a28592a3a943a981938182a0431050a850a4918484a140a1a381a0818031)) = box17503_12_gram2062_run0 := by decide +kernel

private def box17503_12_gram2062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2062_run0.bind (run row17503Orientation.signs 8 0x80949052958092a890a8a28592a3a943a981938182a04310))).map Grid.toRows)
private def box17503_12_gram2062_run8 : Option (Grid 11) := box17503_12_gram2062_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2062_run8_eq : (box17503_12_gram2062_run0.bind (run row17503Orientation.signs 8 0x80949052958092a890a8a28592a3a943a981938182a04310)) = box17503_12_gram2062_run8 := by decide +kernel

private def box17503_12_gram2062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2062_run8.bind (run row17503Orientation.signs 4 0x80949052958092a8))).map Grid.toRows)
private def box17503_12_gram2062_run16 : Option (Grid 11) := box17503_12_gram2062_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2062_run16_eq : (box17503_12_gram2062_run8.bind (run row17503Orientation.signs 4 0x80949052958092a8)) = box17503_12_gram2062_run16 := by decide +kernel

private theorem box17503_12_gram2062_run : box17503_12_gram2061_left.bind (run row17503Orientation.signs 20 0x80949052958092a890a8a28592a3a943a981938182a0431050a850a4918484a140a1a381a0818031) = box17503_12_gram2062_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80949052958092a890a8a28592a3a943a981938182a0431050a850a4918484a140a1a381a0818031 box17503_12_gram2062_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052958092a890a8a28592a3a943a981938182a04310 box17503_12_gram2062_run8_eq (box17503_12_gram2062_run16_eq))

def box17503_12_gram2062 : Tree 11 := .close 20 0x80949052958092a890a8a28592a3a943a981938182a0431050a850a4918484a140a1a381a0818031
private theorem box17503_12_gram2062_checked : box17503_12_gram2062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2061_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2062_run (by decide +kernel)

private def box17503_12_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2061_right.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a94384a1a981a38193814381a081803182a0))).map Grid.toRows)
private def box17503_12_gram2063_run0 : Option (Grid 11) := box17503_12_gram2063_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2063_run0_eq : (box17503_12_gram2061_right.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a94384a1a981a38193814381a081803182a0)) = box17503_12_gram2063_run0 := by decide +kernel

private def box17503_12_gram2063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2063_run0.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a943))).map Grid.toRows)
private def box17503_12_gram2063_run8 : Option (Grid 11) := box17503_12_gram2063_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2063_run8_eq : (box17503_12_gram2063_run0.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a943)) = box17503_12_gram2063_run8 := by decide +kernel

private def box17503_12_gram2063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2063_run8.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a943))).map Grid.toRows)
private def box17503_12_gram2063_run16 : Option (Grid 11) := box17503_12_gram2063_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2063_run16_eq : (box17503_12_gram2063_run8.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a943)) = box17503_12_gram2063_run16 := by decide +kernel

private def box17503_12_gram2063_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2063_run16.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a2855081))).map Grid.toRows)
private def box17503_12_gram2063_run24 : Option (Grid 11) := box17503_12_gram2063_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2063_run24_eq : (box17503_12_gram2063_run16.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939052958092a832a850a84298a2855081)) = box17503_12_gram2063_run24 := by decide +kernel

private def box17503_12_gram2063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2063_run24.bind (run row17503Orientation.signs 5 0x4210409821a4a2934293))).map Grid.toRows)
private def box17503_12_gram2063_run32 : Option (Grid 11) := box17503_12_gram2063_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2063_run32_eq : (box17503_12_gram2063_run24.bind (run row17503Orientation.signs 5 0x4210409821a4a2934293)) = box17503_12_gram2063_run32 := by decide +kernel

private theorem box17503_12_gram2063_run : box17503_12_gram2061_right.bind (run row17503Orientation.signs 37 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a94384a1a981a38193814381a081803182a0) = box17503_12_gram2063_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a94384a1a981a38193814381a081803182a0 box17503_12_gram2063_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a943 box17503_12_gram2063_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a943 box17503_12_gram2063_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a4a29342939052958092a832a850a84298a2855081 box17503_12_gram2063_run24_eq (box17503_12_gram2063_run32_eq))))

def box17503_12_gram2063 : Tree 11 := .close 37 0x4210409821a4a29342939052958092a832a850a84298a285508182a042a093a892a890a8a28551a4a94354a14381408182a051a8a28592a3a94384a1a981a38193814381a081803182a0
private theorem box17503_12_gram2063_checked : box17503_12_gram2063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2061_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2063_run (by decide +kernel)

def box17503_12_gram2061 : Tree 11 := .split 21 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a454a151a8 1 8 (139477666303064) box17503_12_gram2062 box17503_12_gram2063
private theorem box17503_12_gram2061_checked : box17503_12_gram2061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2060_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2061_run box17503_12_gram2061_left_eq box17503_12_gram2061_right_eq box17503_12_gram2062_checked box17503_12_gram2063_checked

private def box17503_12_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2060_right.bind (run row17503Orientation.signs 8 0x328551a454a182a0a25151a454a151a454a153a851a8a285918484a1a081))).map Grid.toRows)
private def box17503_12_gram2064_run0 : Option (Grid 11) := box17503_12_gram2064_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2064_run0_eq : (box17503_12_gram2060_right.bind (run row17503Orientation.signs 8 0x328551a454a182a0a25151a454a151a454a153a851a8a285918484a1a081)) = box17503_12_gram2064_run0 := by decide +kernel

private def box17503_12_gram2064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2064_run0.bind (run row17503Orientation.signs 7 0x328551a454a182a0a25151a454a1))).map Grid.toRows)
private def box17503_12_gram2064_run8 : Option (Grid 11) := box17503_12_gram2064_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2064_run8_eq : (box17503_12_gram2064_run0.bind (run row17503Orientation.signs 7 0x328551a454a182a0a25151a454a1)) = box17503_12_gram2064_run8 := by decide +kernel

private theorem box17503_12_gram2064_run : box17503_12_gram2060_right.bind (run row17503Orientation.signs 15 0x328551a454a182a0a25151a454a151a454a153a851a8a285918484a1a081) = box17503_12_gram2064_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x328551a454a182a0a25151a454a151a454a153a851a8a285918484a1a081 box17503_12_gram2064_run0_eq (box17503_12_gram2064_run8_eq)

private def box17503_12_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2064_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2064_left : Option (Grid 11) := box17503_12_gram2064_leftRows.map Grid.ofRows
private theorem box17503_12_gram2064_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2064_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2064_left := by decide +kernel

private def box17503_12_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2064_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2064_right : Option (Grid 11) := box17503_12_gram2064_rightRows.map Grid.ofRows
private theorem box17503_12_gram2064_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2064_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2064_right := by decide +kernel

private def box17503_12_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2064_left.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a891842193a94384a032a02130431093a89184a94384a140a1a981a38193814381a081))).map Grid.toRows)
private def box17503_12_gram2065_run0 : Option (Grid 11) := box17503_12_gram2065_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2065_run0_eq : (box17503_12_gram2064_left.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a891842193a94384a032a02130431093a89184a94384a140a1a981a38193814381a081)) = box17503_12_gram2065_run0 := by decide +kernel

private def box17503_12_gram2065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2065_run0.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a891842193a94384a032a02130431093a89184))).map Grid.toRows)
private def box17503_12_gram2065_run8 : Option (Grid 11) := box17503_12_gram2065_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2065_run8_eq : (box17503_12_gram2065_run0.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a891842193a94384a032a02130431093a89184)) = box17503_12_gram2065_run8 := by decide +kernel

private def box17503_12_gram2065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2065_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a89184))).map Grid.toRows)
private def box17503_12_gram2065_run16 : Option (Grid 11) := box17503_12_gram2065_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2065_run16_eq : (box17503_12_gram2065_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321090a89184)) = box17503_12_gram2065_run16 := by decide +kernel

private theorem box17503_12_gram2065_run : box17503_12_gram2064_left.bind (run row17503Orientation.signs 24 0x90626032329192312130321090a891842193a94384a032a02130431093a89184a94384a140a1a981a38193814381a081) = box17503_12_gram2065_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90626032329192312130321090a891842193a94384a032a02130431093a89184a94384a140a1a981a38193814381a081 box17503_12_gram2065_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90626032329192312130321090a891842193a94384a032a02130431093a89184 box17503_12_gram2065_run8_eq (box17503_12_gram2065_run16_eq))

def box17503_12_gram2065 : Tree 11 := .close 24 0x90626032329192312130321090a891842193a94384a032a02130431093a89184a94384a140a1a981a38193814381a081
private theorem box17503_12_gram2065_checked : box17503_12_gram2065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2064_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2065_run (by decide +kernel)

private def box17503_12_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2064_right.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1a981a38193814381a081a25180312130))).map Grid.toRows)
private def box17503_12_gram2066_run0 : Option (Grid 11) := box17503_12_gram2066_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2066_run0_eq : (box17503_12_gram2064_right.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1a981a38193814381a081a25180312130)) = box17503_12_gram2066_run0 := by decide +kernel

private def box17503_12_gram2066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2066_run0.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1))).map Grid.toRows)
private def box17503_12_gram2066_run8 : Option (Grid 11) := box17503_12_gram2066_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2066_run8_eq : (box17503_12_gram2066_run0.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1)) = box17503_12_gram2066_run8 := by decide +kernel

private def box17503_12_gram2066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2066_run8.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293))).map Grid.toRows)
private def box17503_12_gram2066_run16 : Option (Grid 11) := box17503_12_gram2066_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2066_run16_eq : (box17503_12_gram2066_run8.bind (run row17503Orientation.signs 8 0x31202154429354a1425192312130321042a551a4a293)) = box17503_12_gram2066_run16 := by decide +kernel

private def box17503_12_gram2066_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2066_run16.bind (run row17503Orientation.signs 3 0x312021544293))).map Grid.toRows)
private def box17503_12_gram2066_run24 : Option (Grid 11) := box17503_12_gram2066_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2066_run24_eq : (box17503_12_gram2066_run16.bind (run row17503Orientation.signs 3 0x312021544293)) = box17503_12_gram2066_run24 := by decide +kernel

private theorem box17503_12_gram2066_run : box17503_12_gram2064_right.bind (run row17503Orientation.signs 27 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1a981a38193814381a081a25180312130) = box17503_12_gram2066_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1a981a38193814381a081a25180312130 box17503_12_gram2066_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1 box17503_12_gram2066_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x31202154429354a1425192312130321042a551a4a293 box17503_12_gram2066_run16_eq (box17503_12_gram2066_run24_eq)))

def box17503_12_gram2066 : Tree 11 := .close 27 0x31202154429354a1425192312130321042a551a4a293219354a132a093a851a89184a94384a1a981a38193814381a081a25180312130
private theorem box17503_12_gram2066_checked : box17503_12_gram2066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2064_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2066_run (by decide +kernel)

def box17503_12_gram2064 : Tree 11 := .split 15 0x328551a454a182a0a25151a454a151a454a153a851a8a285918484a1a081 1 8 (139477666303064) box17503_12_gram2065 box17503_12_gram2066
private theorem box17503_12_gram2064_checked : box17503_12_gram2064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2060_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2064_run box17503_12_gram2064_left_eq box17503_12_gram2064_right_eq box17503_12_gram2065_checked box17503_12_gram2066_checked

def box17503_12_gram2060 : Tree 11 := .split 5 0x904151a4918484a1a081 8 10 (-13398837472053) box17503_12_gram2061 box17503_12_gram2064
private theorem box17503_12_gram2060_checked : box17503_12_gram2060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2059_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2060_run box17503_12_gram2060_left_eq box17503_12_gram2060_right_eq box17503_12_gram2061_checked box17503_12_gram2064_checked

private def box17503_12_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2059_right.bind (run row17503Orientation.signs 4 0x9041918484a1a041))).map Grid.toRows)
private def box17503_12_gram2067_run0 : Option (Grid 11) := box17503_12_gram2067_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2067_run0_eq : (box17503_12_gram2059_right.bind (run row17503Orientation.signs 4 0x9041918484a1a041)) = box17503_12_gram2067_run0 := by decide +kernel

private theorem box17503_12_gram2067_run : box17503_12_gram2059_right.bind (run row17503Orientation.signs 4 0x9041918484a1a041) = box17503_12_gram2067_run0 :=
  box17503_12_gram2067_run0_eq

private def box17503_12_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2067_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2067_left : Option (Grid 11) := box17503_12_gram2067_leftRows.map Grid.ofRows
private theorem box17503_12_gram2067_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2067_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2067_left := by decide +kernel

private def box17503_12_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2067_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2067_right : Option (Grid 11) := box17503_12_gram2067_rightRows.map Grid.ofRows
private theorem box17503_12_gram2067_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2067_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2067_right := by decide +kernel

private def box17503_12_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2067_left.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a051a487a3a371a27195a851a87183a08387a1))).map Grid.toRows)
private def box17503_12_gram2068_run0 : Option (Grid 11) := box17503_12_gram2068_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2068_run0_eq : (box17503_12_gram2067_left.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a051a487a3a371a27195a851a87183a08387a1)) = box17503_12_gram2068_run0 := by decide +kernel

private def box17503_12_gram2068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2068_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a051a4))).map Grid.toRows)
private def box17503_12_gram2068_run8 : Option (Grid 11) := box17503_12_gram2068_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2068_run8_eq : (box17503_12_gram2068_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a051a4)) = box17503_12_gram2068_run8 := by decide +kernel

private def box17503_12_gram2068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2068_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram2068_run16 : Option (Grid 11) := box17503_12_gram2068_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2068_run16_eq : (box17503_12_gram2068_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram2068_run16 := by decide +kernel

private theorem box17503_12_gram2068_run : box17503_12_gram2067_left.bind (run row17503Orientation.signs 19 0xa28582a0a28551a454a182a0a28551a454a182a051a487a3a371a27195a851a87183a08387a1) = box17503_12_gram2068_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28551a454a182a0a28551a454a182a051a487a3a371a27195a851a87183a08387a1 box17503_12_gram2068_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28551a454a182a0a28551a454a182a051a4 box17503_12_gram2068_run8_eq (box17503_12_gram2068_run16_eq))

private def box17503_12_gram2068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2068_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2068_left : Option (Grid 11) := box17503_12_gram2068_leftRows.map Grid.ofRows
private theorem box17503_12_gram2068_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2068_run16 0 0 1 8 (139477666303064) false = box17503_12_gram2068_left := by decide +kernel

private def box17503_12_gram2068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2068_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2068_right : Option (Grid 11) := box17503_12_gram2068_rightRows.map Grid.ofRows
private theorem box17503_12_gram2068_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2068_run16 0 0 1 8 (139477666303064) true = box17503_12_gram2068_right := by decide +kernel

private def box17503_12_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2068_left.bind (run row17503Orientation.signs 8 0x8094905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2069_run0 : Option (Grid 11) := box17503_12_gram2069_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2069_run0_eq : (box17503_12_gram2068_left.bind (run row17503Orientation.signs 8 0x8094905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031)) = box17503_12_gram2069_run0 := by decide +kernel

private def box17503_12_gram2069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2069_run0.bind (run row17503Orientation.signs 8 0x8094905292a890a8a285928595a3a943a9819381438182a053a8))).map Grid.toRows)
private def box17503_12_gram2069_run8 : Option (Grid 11) := box17503_12_gram2069_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2069_run8_eq : (box17503_12_gram2069_run0.bind (run row17503Orientation.signs 8 0x8094905292a890a8a285928595a3a943a9819381438182a053a8)) = box17503_12_gram2069_run8 := by decide +kernel

private def box17503_12_gram2069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2069_run8.bind (run row17503Orientation.signs 5 0x8094905292a890a8a285))).map Grid.toRows)
private def box17503_12_gram2069_run16 : Option (Grid 11) := box17503_12_gram2069_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2069_run16_eq : (box17503_12_gram2069_run8.bind (run row17503Orientation.signs 5 0x8094905292a890a8a285)) = box17503_12_gram2069_run16 := by decide +kernel

private theorem box17503_12_gram2069_run : box17503_12_gram2068_left.bind (run row17503Orientation.signs 21 0x8094905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031) = box17503_12_gram2069_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031 box17503_12_gram2069_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a890a8a285928595a3a943a9819381438182a053a8 box17503_12_gram2069_run8_eq (box17503_12_gram2069_run16_eq))

def box17503_12_gram2069 : Tree 11 := .close 21 0x8094905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031
private theorem box17503_12_gram2069_checked : box17503_12_gram2069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2068_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2069_run (by decide +kernel)

private def box17503_12_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2068_right.bind (run row17503Orientation.signs 8 0x905290a8928595a3a943a37182a093a853a850a87183a083a94387a1a981a3819381438150818031))).map Grid.toRows)
private def box17503_12_gram2070_run0 : Option (Grid 11) := box17503_12_gram2070_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2070_run0_eq : (box17503_12_gram2068_right.bind (run row17503Orientation.signs 8 0x905290a8928595a3a943a37182a093a853a850a87183a083a94387a1a981a3819381438150818031)) = box17503_12_gram2070_run0 := by decide +kernel

private def box17503_12_gram2070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2070_run0.bind (run row17503Orientation.signs 8 0x905290a8928595a3a943a37182a093a853a850a87183a083))).map Grid.toRows)
private def box17503_12_gram2070_run8 : Option (Grid 11) := box17503_12_gram2070_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2070_run8_eq : (box17503_12_gram2070_run0.bind (run row17503Orientation.signs 8 0x905290a8928595a3a943a37182a093a853a850a87183a083)) = box17503_12_gram2070_run8 := by decide +kernel

private def box17503_12_gram2070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2070_run8.bind (run row17503Orientation.signs 4 0x905290a8928595a3))).map Grid.toRows)
private def box17503_12_gram2070_run16 : Option (Grid 11) := box17503_12_gram2070_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2070_run16_eq : (box17503_12_gram2070_run8.bind (run row17503Orientation.signs 4 0x905290a8928595a3)) = box17503_12_gram2070_run16 := by decide +kernel

private theorem box17503_12_gram2070_run : box17503_12_gram2068_right.bind (run row17503Orientation.signs 20 0x905290a8928595a3a943a37182a093a853a850a87183a083a94387a1a981a3819381438150818031) = box17503_12_gram2070_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905290a8928595a3a943a37182a093a853a850a87183a083a94387a1a981a3819381438150818031 box17503_12_gram2070_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905290a8928595a3a943a37182a093a853a850a87183a083 box17503_12_gram2070_run8_eq (box17503_12_gram2070_run16_eq))

def box17503_12_gram2070 : Tree 11 := .close 20 0x905290a8928595a3a943a37182a093a853a850a87183a083a94387a1a981a3819381438150818031
private theorem box17503_12_gram2070_checked : box17503_12_gram2070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2068_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2070_run (by decide +kernel)

def box17503_12_gram2068 : Tree 11 := .split 19 0xa28582a0a28551a454a182a0a28551a454a182a051a487a3a371a27195a851a87183a08387a1 1 8 (139477666303064) box17503_12_gram2069 box17503_12_gram2070
private theorem box17503_12_gram2068_checked : box17503_12_gram2068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2067_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2068_run box17503_12_gram2068_left_eq box17503_12_gram2068_right_eq box17503_12_gram2069_checked box17503_12_gram2070_checked

private def box17503_12_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2067_right.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a31095a875a853a887a5a2859184a08384a1))).map Grid.toRows)
private def box17503_12_gram2071_run0 : Option (Grid 11) := box17503_12_gram2071_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run0_eq : (box17503_12_gram2067_right.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a31095a875a853a887a5a2859184a08384a1)) = box17503_12_gram2071_run0 := by decide +kernel

private def box17503_12_gram2071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_run0.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a310))).map Grid.toRows)
private def box17503_12_gram2071_run8 : Option (Grid 11) := box17503_12_gram2071_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run8_eq : (box17503_12_gram2071_run0.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a310)) = box17503_12_gram2071_run8 := by decide +kernel

private def box17503_12_gram2071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_run8.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a4))).map Grid.toRows)
private def box17503_12_gram2071_run16 : Option (Grid 11) := box17503_12_gram2071_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run16_eq : (box17503_12_gram2071_run8.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a4)) = box17503_12_gram2071_run16 := by decide +kernel

private def box17503_12_gram2071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_run16.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a140515031))).map Grid.toRows)
private def box17503_12_gram2071_run24 : Option (Grid 11) := box17503_12_gram2071_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run24_eq : (box17503_12_gram2071_run16.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a140515031)) = box17503_12_gram2071_run24 := by decide +kernel

private def box17503_12_gram2071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_run24.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a2514051))).map Grid.toRows)
private def box17503_12_gram2071_run32 : Option (Grid 11) := box17503_12_gram2071_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run32_eq : (box17503_12_gram2071_run24.bind (run row17503Orientation.signs 8 0x328554a14051503182a051a450a454a1a2514051)) = box17503_12_gram2071_run32 := by decide +kernel

private def box17503_12_gram2071_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_run32.bind (run row17503Orientation.signs 2 0x328554a1))).map Grid.toRows)
private def box17503_12_gram2071_run40 : Option (Grid 11) := box17503_12_gram2071_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2071_run40_eq : (box17503_12_gram2071_run32.bind (run row17503Orientation.signs 2 0x328554a1)) = box17503_12_gram2071_run40 := by decide +kernel

private theorem box17503_12_gram2071_run : box17503_12_gram2067_right.bind (run row17503Orientation.signs 42 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a31095a875a853a887a5a2859184a08384a1) = box17503_12_gram2071_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a31095a875a853a887a5a2859184a08384a1 box17503_12_gram2071_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a310 box17503_12_gram2071_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a4 box17503_12_gram2071_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a140515031 box17503_12_gram2071_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x328554a14051503182a051a450a454a1a2514051 box17503_12_gram2071_run32_eq (box17503_12_gram2071_run40_eq)))))

private def box17503_12_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2071_run40 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2071_left : Option (Grid 11) := box17503_12_gram2071_leftRows.map Grid.ofRows
private theorem box17503_12_gram2071_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2071_run40 0 0 1 8 (139477666303064) false = box17503_12_gram2071_left := by decide +kernel

private def box17503_12_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2071_run40 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2071_right : Option (Grid 11) := box17503_12_gram2071_rightRows.map Grid.ofRows
private theorem box17503_12_gram2071_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2071_run40 0 0 1 8 (139477666303064) true = box17503_12_gram2071_right := by decide +kernel

private def box17503_12_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_left.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a94340a1a3814381a081a251803121304310))).map Grid.toRows)
private def box17503_12_gram2072_run0 : Option (Grid 11) := box17503_12_gram2072_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2072_run0_eq : (box17503_12_gram2071_left.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a94340a1a3814381a081a251803121304310)) = box17503_12_gram2072_run0 := by decide +kernel

private def box17503_12_gram2072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2072_run0.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a943))).map Grid.toRows)
private def box17503_12_gram2072_run8 : Option (Grid 11) := box17503_12_gram2072_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2072_run8_eq : (box17503_12_gram2072_run0.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a943)) = box17503_12_gram2072_run8 := by decide +kernel

private def box17503_12_gram2072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2072_run8.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a38021704310))).map Grid.toRows)
private def box17503_12_gram2072_run16 : Option (Grid 11) := box17503_12_gram2072_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2072_run16_eq : (box17503_12_gram2072_run8.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a38021704310)) = box17503_12_gram2072_run16 := by decide +kernel

private def box17503_12_gram2072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2072_run16.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a9439052))).map Grid.toRows)
private def box17503_12_gram2072_run24 : Option (Grid 11) := box17503_12_gram2072_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2072_run24_eq : (box17503_12_gram2072_run16.bind (run row17503Orientation.signs 8 0xa932a251a94191802130321093a891a890a821a551a4a293a9439052)) = box17503_12_gram2072_run24 := by decide +kernel

private def box17503_12_gram2072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2072_run24.bind (run row17503Orientation.signs 6 0xa932a251a941918021303210))).map Grid.toRows)
private def box17503_12_gram2072_run32 : Option (Grid 11) := box17503_12_gram2072_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2072_run32_eq : (box17503_12_gram2072_run24.bind (run row17503Orientation.signs 6 0xa932a251a941918021303210)) = box17503_12_gram2072_run32 := by decide +kernel

private theorem box17503_12_gram2072_run : box17503_12_gram2071_left.bind (run row17503Orientation.signs 38 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a94340a1a3814381a081a251803121304310) = box17503_12_gram2072_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a94340a1a3814381a081a251803121304310 box17503_12_gram2072_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a943 box17503_12_gram2072_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a38021704310 box17503_12_gram2072_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a251a94191802130321093a891a890a821a551a4a293a9439052 box17503_12_gram2072_run24_eq (box17503_12_gram2072_run32_eq))))

def box17503_12_gram2072 : Tree 11 := .close 38 0xa932a251a94191802130321093a891a890a821a551a4a293a943905295814381923184a032a0a3802170431093a891a870a8728550a487a37083a94340a1a3814381a081a251803121304310
private theorem box17503_12_gram2072_checked : box17503_12_gram2072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2071_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2072_run (by decide +kernel)

private def box17503_12_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2071_right.bind (run row17503Orientation.signs 8 0x8094905284a19581927172514051215097a875a891a8a15471835183a94387a1a381438150818031))).map Grid.toRows)
private def box17503_12_gram2073_run0 : Option (Grid 11) := box17503_12_gram2073_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2073_run0_eq : (box17503_12_gram2071_right.bind (run row17503Orientation.signs 8 0x8094905284a19581927172514051215097a875a891a8a15471835183a94387a1a381438150818031)) = box17503_12_gram2073_run0 := by decide +kernel

private def box17503_12_gram2073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2073_run0.bind (run row17503Orientation.signs 8 0x8094905284a19581927172514051215097a875a891a8a154))).map Grid.toRows)
private def box17503_12_gram2073_run8 : Option (Grid 11) := box17503_12_gram2073_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2073_run8_eq : (box17503_12_gram2073_run0.bind (run row17503Orientation.signs 8 0x8094905284a19581927172514051215097a875a891a8a154)) = box17503_12_gram2073_run8 := by decide +kernel

private def box17503_12_gram2073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2073_run8.bind (run row17503Orientation.signs 4 0x8094905284a19581))).map Grid.toRows)
private def box17503_12_gram2073_run16 : Option (Grid 11) := box17503_12_gram2073_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2073_run16_eq : (box17503_12_gram2073_run8.bind (run row17503Orientation.signs 4 0x8094905284a19581)) = box17503_12_gram2073_run16 := by decide +kernel

private theorem box17503_12_gram2073_run : box17503_12_gram2071_right.bind (run row17503Orientation.signs 20 0x8094905284a19581927172514051215097a875a891a8a15471835183a94387a1a381438150818031) = box17503_12_gram2073_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905284a19581927172514051215097a875a891a8a15471835183a94387a1a381438150818031 box17503_12_gram2073_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905284a19581927172514051215097a875a891a8a154 box17503_12_gram2073_run8_eq (box17503_12_gram2073_run16_eq))

def box17503_12_gram2073 : Tree 11 := .close 20 0x8094905284a19581927172514051215097a875a891a8a15471835183a94387a1a381438150818031
private theorem box17503_12_gram2073_checked : box17503_12_gram2073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2071_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2073_run (by decide +kernel)

def box17503_12_gram2071 : Tree 11 := .split 42 0x328554a14051503182a051a450a454a1a251405150312130328551a450a454a14051503182a051a450a454a151a454a1a25151a454a193a851a4518340a1a9819381a31095a875a853a887a5a2859184a08384a1 1 8 (139477666303064) box17503_12_gram2072 box17503_12_gram2073
private theorem box17503_12_gram2071_checked : box17503_12_gram2071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2067_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2071_run box17503_12_gram2071_left_eq box17503_12_gram2071_right_eq box17503_12_gram2072_checked box17503_12_gram2073_checked

def box17503_12_gram2067 : Tree 11 := .split 4 0x9041918484a1a041 8 10 (-13398837472053) box17503_12_gram2068 box17503_12_gram2071
private theorem box17503_12_gram2067_checked : box17503_12_gram2067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2059_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2067_run box17503_12_gram2067_left_eq box17503_12_gram2067_right_eq box17503_12_gram2068_checked box17503_12_gram2071_checked

def box17503_12_gram2059 : Tree 11 := .split 1 0x8031 1 10 (187378836967208) box17503_12_gram2060 box17503_12_gram2067
private theorem box17503_12_gram2059_checked : box17503_12_gram2059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2053_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2059_run box17503_12_gram2059_left_eq box17503_12_gram2059_right_eq box17503_12_gram2060_checked box17503_12_gram2067_checked

def box17503_12_gram2053 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram2054 box17503_12_gram2059
theorem box17503_12_gram2053_checked : box17503_12_gram2053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2027_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2053_run box17503_12_gram2053_left_eq box17503_12_gram2053_right_eq box17503_12_gram2054_checked box17503_12_gram2059_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

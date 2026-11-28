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
private theorem box17503_14_gram126_run : box17503_14_gram125_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram125_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram125_left

private def box17503_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram126_left : Option (Grid 11) := box17503_14_gram126_leftRows.map Grid.ofRows
private theorem box17503_14_gram126_left_eq : splitChild? row17503Orientation.signs box17503_14_gram125_left 0 0 8 10 (-126695877778564) false = box17503_14_gram126_left := by decide +kernel

private def box17503_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram126_right : Option (Grid 11) := box17503_14_gram126_rightRows.map Grid.ofRows
private theorem box17503_14_gram126_right_eq : splitChild? row17503Orientation.signs box17503_14_gram125_left 0 0 8 10 (-126695877778564) true = box17503_14_gram126_right := by decide +kernel

private def box17503_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram126_left.bind (run row17503Orientation.signs 4 0xa0414031438153a8))).map Grid.toRows)
private def box17503_14_gram127_run0 : Option (Grid 11) := box17503_14_gram127_run0Rows.map Grid.ofRows
private theorem box17503_14_gram127_run0_eq : (box17503_14_gram126_left.bind (run row17503Orientation.signs 4 0xa0414031438153a8)) = box17503_14_gram127_run0 := by decide +kernel

private theorem box17503_14_gram127_run : box17503_14_gram126_left.bind (run row17503Orientation.signs 4 0xa0414031438153a8) = box17503_14_gram127_run0 :=
  box17503_14_gram127_run0_eq

private def box17503_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram127_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram127_left : Option (Grid 11) := box17503_14_gram127_leftRows.map Grid.ofRows
private theorem box17503_14_gram127_left_eq : splitChild? row17503Orientation.signs box17503_14_gram127_run0 0 0 1 8 (176708850399454) false = box17503_14_gram127_left := by decide +kernel

private def box17503_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram127_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram127_right : Option (Grid 11) := box17503_14_gram127_rightRows.map Grid.ofRows
private theorem box17503_14_gram127_right_eq : splitChild? row17503Orientation.signs box17503_14_gram127_run0 0 0 1 8 (176708850399454) true = box17503_14_gram127_right := by decide +kernel

private def box17503_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram127_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a175a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram128_run0 : Option (Grid 11) := box17503_14_gram128_run0Rows.map Grid.ofRows
private theorem box17503_14_gram128_run0_eq : (box17503_14_gram127_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a175a8918487a3518384a1a381a0818031)) = box17503_14_gram128_run0 := by decide +kernel

private def box17503_14_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram128_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a1))).map Grid.toRows)
private def box17503_14_gram128_run8 : Option (Grid 11) := box17503_14_gram128_run8Rows.map Grid.ofRows
private theorem box17503_14_gram128_run8_eq : (box17503_14_gram128_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a1)) = box17503_14_gram128_run8 := by decide +kernel

private def box17503_14_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram128_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a1))).map Grid.toRows)
private def box17503_14_gram128_run16 : Option (Grid 11) := box17503_14_gram128_run16Rows.map Grid.ofRows
private theorem box17503_14_gram128_run16_eq : (box17503_14_gram128_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a1)) = box17503_14_gram128_run16 := by decide +kernel

private def box17503_14_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram128_run16.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a05187))).map Grid.toRows)
private def box17503_14_gram128_run24 : Option (Grid 11) := box17503_14_gram128_run24Rows.map Grid.ofRows
private theorem box17503_14_gram128_run24_eq : (box17503_14_gram128_run16.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a05187)) = box17503_14_gram128_run24 := by decide +kernel

private def box17503_14_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram128_run24.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276))).map Grid.toRows)
private def box17503_14_gram128_run32 : Option (Grid 11) := box17503_14_gram128_run32Rows.map Grid.ofRows
private theorem box17503_14_gram128_run32_eq : (box17503_14_gram128_run24.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a92182a021a0a98051879276)) = box17503_14_gram128_run32 := by decide +kernel

private def box17503_14_gram128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram128_run32.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_14_gram128_run40 : Option (Grid 11) := box17503_14_gram128_run40Rows.map Grid.ofRows
private theorem box17503_14_gram128_run40_eq : (box17503_14_gram128_run32.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_14_gram128_run40 := by decide +kernel

private theorem box17503_14_gram128_run : box17503_14_gram127_left.bind (run row17503Orientation.signs 44 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a175a8918487a3518384a1a381a0818031) = box17503_14_gram128_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a175a8918487a3518384a1a381a0818031 box17503_14_gram128_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a1 box17503_14_gram128_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a1 box17503_14_gram128_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a05187 box17503_14_gram128_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a251a92182a021a0a98051879276 box17503_14_gram128_run32_eq (box17503_14_gram128_run40_eq)))))

def box17503_14_gram128 : Tree 11 := .close 44 0x21a77296a28597a192a1a251a92182a021a0a98051879276905275a172a1a2519541904121a0518750879276a07350a275a154a172a140a19781a25151a85187a087708387a175a175a8918487a3518384a1a381a0818031
private theorem box17503_14_gram128_checked : box17503_14_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram128_run (by decide +kernel)

private def box17503_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram127_right.bind (run row17503Orientation.signs 7 0x70a8a04140314381a08184318031))).map Grid.toRows)
private def box17503_14_gram129_run0 : Option (Grid 11) := box17503_14_gram129_run0Rows.map Grid.ofRows
private theorem box17503_14_gram129_run0_eq : (box17503_14_gram127_right.bind (run row17503Orientation.signs 7 0x70a8a04140314381a08184318031)) = box17503_14_gram129_run0 := by decide +kernel

private theorem box17503_14_gram129_run : box17503_14_gram127_right.bind (run row17503Orientation.signs 7 0x70a8a04140314381a08184318031) = box17503_14_gram129_run0 :=
  box17503_14_gram129_run0_eq

private def box17503_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram129_run0 0 0 1 10 (15741129565987) false).map Grid.toRows)
private def box17503_14_gram129_left : Option (Grid 11) := box17503_14_gram129_leftRows.map Grid.ofRows
private theorem box17503_14_gram129_left_eq : splitChild? row17503Orientation.signs box17503_14_gram129_run0 0 0 1 10 (15741129565987) false = box17503_14_gram129_left := by decide +kernel

private def box17503_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram129_run0 0 0 1 10 (15741129565987) true).map Grid.toRows)
private def box17503_14_gram129_right : Option (Grid 11) := box17503_14_gram129_rightRows.map Grid.ofRows
private theorem box17503_14_gram129_right_eq : splitChild? row17503Orientation.signs box17503_14_gram129_run0 0 0 1 10 (15741129565987) true = box17503_14_gram129_right := by decide +kernel

private def box17503_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram129_left.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984918487a3a07384a170a140a1a381a041))).map Grid.toRows)
private def box17503_14_gram130_run0 : Option (Grid 11) := box17503_14_gram130_run0Rows.map Grid.ofRows
private theorem box17503_14_gram130_run0_eq : (box17503_14_gram129_left.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984918487a3a07384a170a140a1a381a041)) = box17503_14_gram130_run0 := by decide +kernel

private def box17503_14_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run0.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984))).map Grid.toRows)
private def box17503_14_gram130_run8 : Option (Grid 11) := box17503_14_gram130_run8Rows.map Grid.ofRows
private theorem box17503_14_gram130_run8_eq : (box17503_14_gram130_run0.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984)) = box17503_14_gram130_run8 := by decide +kernel

private def box17503_14_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run8.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a1))).map Grid.toRows)
private def box17503_14_gram130_run16 : Option (Grid 11) := box17503_14_gram130_run16Rows.map Grid.ofRows
private theorem box17503_14_gram130_run16_eq : (box17503_14_gram130_run8.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a1)) = box17503_14_gram130_run16 := by decide +kernel

private def box17503_14_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run16.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251))).map Grid.toRows)
private def box17503_14_gram130_run24 : Option (Grid 11) := box17503_14_gram130_run24Rows.map Grid.ofRows
private theorem box17503_14_gram130_run24_eq : (box17503_14_gram130_run16.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251)) = box17503_14_gram130_run24 := by decide +kernel

private def box17503_14_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run24.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a25121505187))).map Grid.toRows)
private def box17503_14_gram130_run32 : Option (Grid 11) := box17503_14_gram130_run32Rows.map Grid.ofRows
private theorem box17503_14_gram130_run32_eq : (box17503_14_gram130_run24.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a25121505187)) = box17503_14_gram130_run32 := by decide +kernel

private def box17503_14_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run32.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276))).map Grid.toRows)
private def box17503_14_gram130_run40 : Option (Grid 11) := box17503_14_gram130_run40Rows.map Grid.ofRows
private theorem box17503_14_gram130_run40_eq : (box17503_14_gram130_run32.bind (run row17503Orientation.signs 8 0x905295a192a12130a92095205120321021a950879276)) = box17503_14_gram130_run40 := by decide +kernel

private def box17503_14_gram130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram130_run40.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_14_gram130_run48 : Option (Grid 11) := box17503_14_gram130_run48Rows.map Grid.ofRows
private theorem box17503_14_gram130_run48_eq : (box17503_14_gram130_run40.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_14_gram130_run48 := by decide +kernel

private theorem box17503_14_gram130_run : box17503_14_gram129_left.bind (run row17503Orientation.signs 51 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984918487a3a07384a170a140a1a381a041) = box17503_14_gram130_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984918487a3a07384a170a140a1a381a041 box17503_14_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984 box17503_14_gram130_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a1 box17503_14_gram130_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251 box17503_14_gram130_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a25121505187 box17503_14_gram130_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a12130a92095205120321021a950879276 box17503_14_gram130_run40_eq (box17503_14_gram130_run48_eq))))))

def box17503_14_gram130 : Tree 11 := .close 51 0x905295a192a12130a92095205120321021a950879276a07350a2905275a172a1a2512150518750879276908450a275a172a170a1a251a041403195a851a8518797a187a175a140a14381a9419041512051a850a8a984918487a3a07384a170a140a1a381a041
private theorem box17503_14_gram130_checked : box17503_14_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram130_run (by decide +kernel)

private def box17503_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram129_right.bind (run row17503Orientation.signs 8 0xa041403197a143819041a984918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram131_run0 : Option (Grid 11) := box17503_14_gram131_run0Rows.map Grid.ofRows
private theorem box17503_14_gram131_run0_eq : (box17503_14_gram129_right.bind (run row17503Orientation.signs 8 0xa041403197a143819041a984918484a140a1a081)) = box17503_14_gram131_run0 := by decide +kernel

private def box17503_14_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram131_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_14_gram131_run8 : Option (Grid 11) := box17503_14_gram131_run8Rows.map Grid.ofRows
private theorem box17503_14_gram131_run8_eq : (box17503_14_gram131_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_14_gram131_run8 := by decide +kernel

private theorem box17503_14_gram131_run : box17503_14_gram129_right.bind (run row17503Orientation.signs 10 0xa041403197a143819041a984918484a140a1a081) = box17503_14_gram131_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403197a143819041a984918484a140a1a081 box17503_14_gram131_run0_eq (box17503_14_gram131_run8_eq)

private def box17503_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram131_run8 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram131_left : Option (Grid 11) := box17503_14_gram131_leftRows.map Grid.ofRows
private theorem box17503_14_gram131_left_eq : splitChild? row17503Orientation.signs box17503_14_gram131_run8 0 0 8 10 (-139024183135517) false = box17503_14_gram131_left := by decide +kernel

private def box17503_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram131_run8 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram131_right : Option (Grid 11) := box17503_14_gram131_rightRows.map Grid.ofRows
private theorem box17503_14_gram131_right_eq : splitChild? row17503Orientation.signs box17503_14_gram131_run8 0 0 8 10 (-139024183135517) true = box17503_14_gram131_right := by decide +kernel

private def box17503_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram131_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a190a14381512095a850a8a98484a1a081))).map Grid.toRows)
private def box17503_14_gram132_run0 : Option (Grid 11) := box17503_14_gram132_run0Rows.map Grid.ofRows
private theorem box17503_14_gram132_run0_eq : (box17503_14_gram131_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a190a14381512095a850a8a98484a1a081)) = box17503_14_gram132_run0 := by decide +kernel

private def box17503_14_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram132_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a1))).map Grid.toRows)
private def box17503_14_gram132_run8 : Option (Grid 11) := box17503_14_gram132_run8Rows.map Grid.ofRows
private theorem box17503_14_gram132_run8_eq : (box17503_14_gram132_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a1)) = box17503_14_gram132_run8 := by decide +kernel

private def box17503_14_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram132_run8.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a59084))).map Grid.toRows)
private def box17503_14_gram132_run16 : Option (Grid 11) := box17503_14_gram132_run16Rows.map Grid.ofRows
private theorem box17503_14_gram132_run16_eq : (box17503_14_gram132_run8.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a59084)) = box17503_14_gram132_run16 := by decide +kernel

private def box17503_14_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram132_run16.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a1))).map Grid.toRows)
private def box17503_14_gram132_run24 : Option (Grid 11) := box17503_14_gram132_run24Rows.map Grid.ofRows
private theorem box17503_14_gram132_run24_eq : (box17503_14_gram132_run16.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951879276905287a1)) = box17503_14_gram132_run24 := by decide +kernel

private def box17503_14_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram132_run24.bind (run row17503Orientation.signs 5 0xa092a05292a1a251a290))).map Grid.toRows)
private def box17503_14_gram132_run32 : Option (Grid 11) := box17503_14_gram132_run32Rows.map Grid.ofRows
private theorem box17503_14_gram132_run32_eq : (box17503_14_gram132_run24.bind (run row17503Orientation.signs 5 0xa092a05292a1a251a290)) = box17503_14_gram132_run32 := by decide +kernel

private theorem box17503_14_gram132_run : box17503_14_gram131_left.bind (run row17503Orientation.signs 37 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a190a14381512095a850a8a98484a1a081) = box17503_14_gram132_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a190a14381512095a850a8a98484a1a081 box17503_14_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a1 box17503_14_gram132_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a59084 box17503_14_gram132_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a05292a1a251a29021305120321021a951879276905287a1 box17503_14_gram132_run24_eq (box17503_14_gram132_run32_eq))))

def box17503_14_gram132 : Tree 11 := .close 37 0xa092a05292a1a251a29021305120321021a951879276905287a192a172a1a25121a050a8927687a5908450a275a172a1a251a041403151a897a190a14381512095a850a8a98484a1a081
private theorem box17503_14_gram132_checked : box17503_14_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram131_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram132_run (by decide +kernel)

private def box17503_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram131_right.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a25151a8a087708387a1512050a887a3a381))).map Grid.toRows)
private def box17503_14_gram133_run0 : Option (Grid 11) := box17503_14_gram133_run0Rows.map Grid.ofRows
private theorem box17503_14_gram133_run0_eq : (box17503_14_gram131_right.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a25151a8a087708387a1512050a887a3a381)) = box17503_14_gram133_run0 := by decide +kernel

private def box17503_14_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram133_run0.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a251))).map Grid.toRows)
private def box17503_14_gram133_run8 : Option (Grid 11) := box17503_14_gram133_run8Rows.map Grid.ofRows
private theorem box17503_14_gram133_run8_eq : (box17503_14_gram133_run0.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a251)) = box17503_14_gram133_run8 := by decide +kernel

private def box17503_14_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram133_run8.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1))).map Grid.toRows)
private def box17503_14_gram133_run16 : Option (Grid 11) := box17503_14_gram133_run16Rows.map Grid.ofRows
private theorem box17503_14_gram133_run16_eq : (box17503_14_gram133_run8.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1)) = box17503_14_gram133_run16 := by decide +kernel

private def box17503_14_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram133_run16.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a0))).map Grid.toRows)
private def box17503_14_gram133_run24 : Option (Grid 11) := box17503_14_gram133_run24Rows.map Grid.ofRows
private theorem box17503_14_gram133_run24_eq : (box17503_14_gram133_run16.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a0)) = box17503_14_gram133_run24 := by decide +kernel

private def box17503_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram133_run24.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762))).map Grid.toRows)
private def box17503_14_gram133_run32 : Option (Grid 11) := box17503_14_gram133_run32Rows.map Grid.ofRows
private theorem box17503_14_gram133_run32_eq : (box17503_14_gram133_run24.bind (run row17503Orientation.signs 8 0x542142a021a042905120421021a950a840989276a28590a2a0929762)) = box17503_14_gram133_run32 := by decide +kernel

private def box17503_14_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram133_run32.bind (run row17503Orientation.signs 6 0x542142a021a0429051204210))).map Grid.toRows)
private def box17503_14_gram133_run40 : Option (Grid 11) := box17503_14_gram133_run40Rows.map Grid.ofRows
private theorem box17503_14_gram133_run40_eq : (box17503_14_gram133_run32.bind (run row17503Orientation.signs 6 0x542142a021a0429051204210)) = box17503_14_gram133_run40 := by decide +kernel

private theorem box17503_14_gram133_run : box17503_14_gram131_right.bind (run row17503Orientation.signs 46 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a25151a8a087708387a1512050a887a3a381) = box17503_14_gram133_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a25151a8a087708387a1512050a887a3a381 box17503_14_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a251 box17503_14_gram133_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1 box17503_14_gram133_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a0 box17503_14_gram133_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x542142a021a042905120421021a950a840989276a28590a2a0929762 box17503_14_gram133_run32_eq (box17503_14_gram133_run40_eq)))))

def box17503_14_gram133 : Tree 11 := .close 46 0x542142a021a042905120421021a950a840989276a28590a2a0929762905297a192a172a1a251a92182a021a021a99276a28572a1a25182a021a054a1a25121a05187908475a190a140a1a25151a8a087708387a1512050a887a3a381
private theorem box17503_14_gram133_checked : box17503_14_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram131_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram133_run (by decide +kernel)

def box17503_14_gram131 : Tree 11 := .split 10 0xa041403197a143819041a984918484a140a1a081 8 10 (-139024183135517) box17503_14_gram132 box17503_14_gram133
private theorem box17503_14_gram131_checked : box17503_14_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram131_run box17503_14_gram131_left_eq box17503_14_gram131_right_eq box17503_14_gram132_checked box17503_14_gram133_checked

def box17503_14_gram129 : Tree 11 := .split 7 0x70a8a04140314381a08184318031 1 10 (15741129565987) box17503_14_gram130 box17503_14_gram131
private theorem box17503_14_gram129_checked : box17503_14_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram129_run box17503_14_gram129_left_eq box17503_14_gram129_right_eq box17503_14_gram130_checked box17503_14_gram131_checked

def box17503_14_gram127 : Tree 11 := .split 4 0xa0414031438153a8 1 8 (176708850399454) box17503_14_gram128 box17503_14_gram129
private theorem box17503_14_gram127_checked : box17503_14_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram127_run box17503_14_gram127_left_eq box17503_14_gram127_right_eq box17503_14_gram128_checked box17503_14_gram129_checked

private def box17503_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram126_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_14_gram134_run0 : Option (Grid 11) := box17503_14_gram134_run0Rows.map Grid.ofRows
private theorem box17503_14_gram134_run0_eq : (box17503_14_gram126_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_14_gram134_run0 := by decide +kernel

private theorem box17503_14_gram134_run : box17503_14_gram126_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_14_gram134_run0 :=
  box17503_14_gram134_run0_eq

private def box17503_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram134_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram134_left : Option (Grid 11) := box17503_14_gram134_leftRows.map Grid.ofRows
private theorem box17503_14_gram134_left_eq : splitChild? row17503Orientation.signs box17503_14_gram134_run0 0 0 1 8 (176708850399454) false = box17503_14_gram134_left := by decide +kernel

private def box17503_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram134_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram134_right : Option (Grid 11) := box17503_14_gram134_rightRows.map Grid.ofRows
private theorem box17503_14_gram134_right_eq : splitChild? row17503Orientation.signs box17503_14_gram134_run0 0 0 1 8 (176708850399454) true = box17503_14_gram134_right := by decide +kernel

private def box17503_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram134_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a851a8918487a3518384a1a38143818031))).map Grid.toRows)
private def box17503_14_gram135_run0 : Option (Grid 11) := box17503_14_gram135_run0Rows.map Grid.ofRows
private theorem box17503_14_gram135_run0_eq : (box17503_14_gram134_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a851a8918487a3518384a1a38143818031)) = box17503_14_gram135_run0 := by decide +kernel

private def box17503_14_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram135_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a8))).map Grid.toRows)
private def box17503_14_gram135_run8 : Option (Grid 11) := box17503_14_gram135_run8Rows.map Grid.ofRows
private theorem box17503_14_gram135_run8_eq : (box17503_14_gram135_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a8)) = box17503_14_gram135_run8 := by decide +kernel

private def box17503_14_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram135_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a28570839043))).map Grid.toRows)
private def box17503_14_gram135_run16 : Option (Grid 11) := box17503_14_gram135_run16Rows.map Grid.ofRows
private theorem box17503_14_gram135_run16_eq : (box17503_14_gram135_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a28570839043)) = box17503_14_gram135_run16 := by decide +kernel

private def box17503_14_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram135_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a251))).map Grid.toRows)
private def box17503_14_gram135_run24 : Option (Grid 11) := box17503_14_gram135_run24Rows.map Grid.ofRows
private theorem box17503_14_gram135_run24_eq : (box17503_14_gram135_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a182a19781a871a251)) = box17503_14_gram135_run24 := by decide +kernel

private def box17503_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram135_run24.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_14_gram135_run32 : Option (Grid 11) := box17503_14_gram135_run32Rows.map Grid.ofRows
private theorem box17503_14_gram135_run32_eq : (box17503_14_gram135_run24.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_14_gram135_run32 := by decide +kernel

private theorem box17503_14_gram135_run : box17503_14_gram134_left.bind (run row17503Orientation.signs 35 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a851a8918487a3518384a1a38143818031) = box17503_14_gram135_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a851a8918487a3518384a1a38143818031 box17503_14_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a8 box17503_14_gram135_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a28570839043 box17503_14_gram135_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a285728592a182a19781a871a251 box17503_14_gram135_run24_eq (box17503_14_gram135_run32_eq))))

def box17503_14_gram135 : Tree 11 := .close 35 0x21a921a772969276a285728592a182a19781a871a25121a0a980a1875187a087a2857083904387a175a182a14381a2519041403171a851a8918487a3518384a1a38143818031
private theorem box17503_14_gram135_checked : box17503_14_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram135_run (by decide +kernel)

private def box17503_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram134_right.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1438153a8918487a384a1a38184318031))).map Grid.toRows)
private def box17503_14_gram136_run0 : Option (Grid 11) := box17503_14_gram136_run0Rows.map Grid.ofRows
private theorem box17503_14_gram136_run0_eq : (box17503_14_gram134_right.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1438153a8918487a384a1a38184318031)) = box17503_14_gram136_run0 := by decide +kernel

private def box17503_14_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram136_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1))).map Grid.toRows)
private def box17503_14_gram136_run8 : Option (Grid 11) := box17503_14_gram136_run8Rows.map Grid.ofRows
private theorem box17503_14_gram136_run8_eq : (box17503_14_gram136_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1)) = box17503_14_gram136_run8 := by decide +kernel

private def box17503_14_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram136_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481))).map Grid.toRows)
private def box17503_14_gram136_run16 : Option (Grid 11) := box17503_14_gram136_run16Rows.map Grid.ofRows
private theorem box17503_14_gram136_run16_eq : (box17503_14_gram136_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481)) = box17503_14_gram136_run16 := by decide +kernel

private def box17503_14_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram136_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041))).map Grid.toRows)
private def box17503_14_gram136_run24 : Option (Grid 11) := box17503_14_gram136_run24Rows.map Grid.ofRows
private theorem box17503_14_gram136_run24_eq : (box17503_14_gram136_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041)) = box17503_14_gram136_run24 := by decide +kernel

private def box17503_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram136_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276))).map Grid.toRows)
private def box17503_14_gram136_run32 : Option (Grid 11) := box17503_14_gram136_run32Rows.map Grid.ofRows
private theorem box17503_14_gram136_run32_eq : (box17503_14_gram136_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697a4976292a172a1a251a92121a09276)) = box17503_14_gram136_run32 := by decide +kernel

private def box17503_14_gram136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram136_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_14_gram136_run40 : Option (Grid 11) := box17503_14_gram136_run40Rows.map Grid.ofRows
private theorem box17503_14_gram136_run40_eq : (box17503_14_gram136_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_14_gram136_run40 := by decide +kernel

private theorem box17503_14_gram136_run : box17503_14_gram134_right.bind (run row17503Orientation.signs 44 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1438153a8918487a384a1a38184318031) = box17503_14_gram136_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1438153a8918487a384a1a38184318031 box17503_14_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1 box17503_14_gram136_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481 box17503_14_gram136_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041 box17503_14_gram136_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a721977296927697a4976292a172a1a251a92121a09276 box17503_14_gram136_run32_eq (box17503_14_gram136_run40_eq)))))

def box17503_14_gram136 : Tree 11 := .close 44 0x21a721977296927697a4976292a172a1a251a92121a09276a251725121a0a980518775a1a2519041215051875087904375a140a197817481a041403151a8a08751837083a07387a1438153a8918487a384a1a38184318031
private theorem box17503_14_gram136_checked : box17503_14_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram136_run (by decide +kernel)

def box17503_14_gram134 : Tree 11 := .split 2 0x53a8a381 1 8 (176708850399454) box17503_14_gram135 box17503_14_gram136
private theorem box17503_14_gram134_checked : box17503_14_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram134_run box17503_14_gram134_left_eq box17503_14_gram134_right_eq box17503_14_gram135_checked box17503_14_gram136_checked

def box17503_14_gram126 : Tree 11 := .split 0 0x0 8 10 (-126695877778564) box17503_14_gram127 box17503_14_gram134
theorem box17503_14_gram126_checked : box17503_14_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram126_run box17503_14_gram126_left_eq box17503_14_gram126_right_eq box17503_14_gram127_checked box17503_14_gram134_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

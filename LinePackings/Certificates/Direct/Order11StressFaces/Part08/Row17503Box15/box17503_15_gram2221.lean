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
private theorem box17503_15_gram2221_run : box17503_15_gram2220_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2220_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2220_left

private def box17503_15_gram2221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2220_left 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2221_left : Option (Grid 11) := box17503_15_gram2221_leftRows.map Grid.ofRows
private theorem box17503_15_gram2221_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2220_left 0 0 8 10 (-41473249224938) false = box17503_15_gram2221_left := by decide +kernel

private def box17503_15_gram2221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2220_left 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2221_right : Option (Grid 11) := box17503_15_gram2221_rightRows.map Grid.ofRows
private theorem box17503_15_gram2221_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2220_left 0 0 8 10 (-41473249224938) true = box17503_15_gram2221_right := by decide +kernel

private def box17503_15_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2221_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_15_gram2222_run0 : Option (Grid 11) := box17503_15_gram2222_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2222_run0_eq : (box17503_15_gram2221_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_15_gram2222_run0 := by decide +kernel

private theorem box17503_15_gram2222_run : box17503_15_gram2221_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_15_gram2222_run0 :=
  box17503_15_gram2222_run0_eq

private def box17503_15_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2222_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2222_left : Option (Grid 11) := box17503_15_gram2222_leftRows.map Grid.ofRows
private theorem box17503_15_gram2222_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2222_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2222_left := by decide +kernel

private def box17503_15_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2222_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2222_right : Option (Grid 11) := box17503_15_gram2222_rightRows.map Grid.ofRows
private theorem box17503_15_gram2222_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2222_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2222_right := by decide +kernel

private def box17503_15_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2222_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2223_run0 : Option (Grid 11) := box17503_15_gram2223_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2223_run0_eq : (box17503_15_gram2222_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2223_run0 := by decide +kernel

private theorem box17503_15_gram2223_run : box17503_15_gram2222_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2223_run0 :=
  box17503_15_gram2223_run0_eq

private def box17503_15_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2223_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2223_left : Option (Grid 11) := box17503_15_gram2223_leftRows.map Grid.ofRows
private theorem box17503_15_gram2223_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2223_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2223_left := by decide +kernel

private def box17503_15_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2223_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2223_right : Option (Grid 11) := box17503_15_gram2223_rightRows.map Grid.ofRows
private theorem box17503_15_gram2223_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2223_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2223_right := by decide +kernel

private def box17503_15_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2223_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381))).map Grid.toRows)
private def box17503_15_gram2224_run0 : Option (Grid 11) := box17503_15_gram2224_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2224_run0_eq : (box17503_15_gram2223_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381)) = box17503_15_gram2224_run0 := by decide +kernel

private def box17503_15_gram2224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2224_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_15_gram2224_run8 : Option (Grid 11) := box17503_15_gram2224_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2224_run8_eq : (box17503_15_gram2224_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_15_gram2224_run8 := by decide +kernel

private theorem box17503_15_gram2224_run : box17503_15_gram2223_left.bind (run row17503Orientation.signs 10 0x93a8a943954354a1438193a853a851a884a1a381) = box17503_15_gram2224_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a943954354a1438193a853a851a884a1a381 box17503_15_gram2224_run0_eq (box17503_15_gram2224_run8_eq)

private def box17503_15_gram2224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2224_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2224_left : Option (Grid 11) := box17503_15_gram2224_leftRows.map Grid.ofRows
private theorem box17503_15_gram2224_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2224_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2224_left := by decide +kernel

private def box17503_15_gram2224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2224_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2224_right : Option (Grid 11) := box17503_15_gram2224_rightRows.map Grid.ofRows
private theorem box17503_15_gram2224_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2224_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2224_right := by decide +kernel

private def box17503_15_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2224_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a891a851a850a89184a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2225_run0 : Option (Grid 11) := box17503_15_gram2225_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2225_run0_eq : (box17503_15_gram2224_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a891a851a850a89184a94384a1a381a081)) = box17503_15_gram2225_run0 := by decide +kernel

private def box17503_15_gram2225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2225_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a8))).map Grid.toRows)
private def box17503_15_gram2225_run8 : Option (Grid 11) := box17503_15_gram2225_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2225_run8_eq : (box17503_15_gram2225_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a8)) = box17503_15_gram2225_run8 := by decide +kernel

private def box17503_15_gram2225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2225_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098))).map Grid.toRows)
private def box17503_15_gram2225_run16 : Option (Grid 11) := box17503_15_gram2225_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2225_run16_eq : (box17503_15_gram2225_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a04195a84098)) = box17503_15_gram2225_run16 := by decide +kernel

private theorem box17503_15_gram2225_run : box17503_15_gram2224_left.bind (run row17503Orientation.signs 24 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a891a851a850a89184a94384a1a381a081) = box17503_15_gram2225_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a891a851a850a89184a94384a1a381a081 box17503_15_gram2225_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a8 box17503_15_gram2225_run8_eq (box17503_15_gram2225_run16_eq))

def box17503_15_gram2225 : Tree 11 := .close 24 0x8094905292a150a140a1a04195a84098a943905292a14381a251215095a893a891a851a850a89184a94384a1a381a081
private theorem box17503_15_gram2225_checked : box17503_15_gram2225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2224_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2225_run (by decide +kernel)

private def box17503_15_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2224_right.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a04184904098905292a1a251215095a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2226_run0 : Option (Grid 11) := box17503_15_gram2226_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2226_run0_eq : (box17503_15_gram2224_right.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a04184904098905292a1a251215095a851a850a8a94384a140a1a381a081)) = box17503_15_gram2226_run0 := by decide +kernel

private def box17503_15_gram2226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2226_run0.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a04184904098905292a1a2512150))).map Grid.toRows)
private def box17503_15_gram2226_run8 : Option (Grid 11) := box17503_15_gram2226_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2226_run8_eq : (box17503_15_gram2226_run0.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a04184904098905292a1a2512150)) = box17503_15_gram2226_run8 := by decide +kernel

private def box17503_15_gram2226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2226_run8.bind (run row17503Orientation.signs 4 0x9084905280a150a1))).map Grid.toRows)
private def box17503_15_gram2226_run16 : Option (Grid 11) := box17503_15_gram2226_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2226_run16_eq : (box17503_15_gram2226_run8.bind (run row17503Orientation.signs 4 0x9084905280a150a1)) = box17503_15_gram2226_run16 := by decide +kernel

private theorem box17503_15_gram2226_run : box17503_15_gram2224_right.bind (run row17503Orientation.signs 20 0x9084905280a150a140a1a04184904098905292a1a251215095a851a850a8a94384a140a1a381a081) = box17503_15_gram2226_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9084905280a150a140a1a04184904098905292a1a251215095a851a850a8a94384a140a1a381a081 box17503_15_gram2226_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9084905280a150a140a1a04184904098905292a1a2512150 box17503_15_gram2226_run8_eq (box17503_15_gram2226_run16_eq))

def box17503_15_gram2226 : Tree 11 := .close 20 0x9084905280a150a140a1a04184904098905292a1a251215095a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2226_checked : box17503_15_gram2226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2224_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2226_run (by decide +kernel)

def box17503_15_gram2224 : Tree 11 := .split 10 0x93a8a943954354a1438193a853a851a884a1a381 8 10 (-47612569446528) box17503_15_gram2225 box17503_15_gram2226
private theorem box17503_15_gram2224_checked : box17503_15_gram2224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2223_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2224_run box17503_15_gram2224_left_eq box17503_15_gram2224_right_eq box17503_15_gram2225_checked box17503_15_gram2226_checked

private def box17503_15_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2223_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381))).map Grid.toRows)
private def box17503_15_gram2227_run0 : Option (Grid 11) := box17503_15_gram2227_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2227_run0_eq : (box17503_15_gram2223_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381)) = box17503_15_gram2227_run0 := by decide +kernel

private def box17503_15_gram2227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2227_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_15_gram2227_run8 : Option (Grid 11) := box17503_15_gram2227_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2227_run8_eq : (box17503_15_gram2227_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_15_gram2227_run8 := by decide +kernel

private theorem box17503_15_gram2227_run : box17503_15_gram2223_right.bind (run row17503Orientation.signs 10 0x93a8a943954354a1438193a853a851a884a1a381) = box17503_15_gram2227_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a943954354a1438193a853a851a884a1a381 box17503_15_gram2227_run0_eq (box17503_15_gram2227_run8_eq)

private def box17503_15_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2227_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2227_left : Option (Grid 11) := box17503_15_gram2227_leftRows.map Grid.ofRows
private theorem box17503_15_gram2227_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2227_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2227_left := by decide +kernel

private def box17503_15_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2227_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2227_right : Option (Grid 11) := box17503_15_gram2227_rightRows.map Grid.ofRows
private theorem box17503_15_gram2227_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2227_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2227_right := by decide +kernel

private def box17503_15_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2227_left.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2228_run0 : Option (Grid 11) := box17503_15_gram2228_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2228_run0_eq : (box17503_15_gram2227_left.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2228_run0 := by decide +kernel

private def box17503_15_gram2228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2228_run0.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a8))).map Grid.toRows)
private def box17503_15_gram2228_run8 : Option (Grid 11) := box17503_15_gram2228_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2228_run8_eq : (box17503_15_gram2228_run0.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a8)) = box17503_15_gram2228_run8 := by decide +kernel

private def box17503_15_gram2228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2228_run8.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043))).map Grid.toRows)
private def box17503_15_gram2228_run16 : Option (Grid 11) := box17503_15_gram2228_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2228_run16_eq : (box17503_15_gram2228_run8.bind (run row17503Orientation.signs 8 0x40988094905292a150a140a1a941a041913095a893a84098a9439043)) = box17503_15_gram2228_run16 := by decide +kernel

private def box17503_15_gram2228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2228_run16.bind (run row17503Orientation.signs 6 0x40988094905292a150a140a1))).map Grid.toRows)
private def box17503_15_gram2228_run24 : Option (Grid 11) := box17503_15_gram2228_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2228_run24_eq : (box17503_15_gram2228_run16.bind (run row17503Orientation.signs 6 0x40988094905292a150a140a1)) = box17503_15_gram2228_run24 := by decide +kernel

private theorem box17503_15_gram2228_run : box17503_15_gram2227_left.bind (run row17503Orientation.signs 30 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram2228_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081 box17503_15_gram2228_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a8 box17503_15_gram2228_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292a150a140a1a941a041913095a893a84098a9439043 box17503_15_gram2228_run16_eq (box17503_15_gram2228_run24_eq)))

def box17503_15_gram2228 : Tree 11 := .close 30 0x40988094905292a150a140a1a941a041913095a893a84098a9439043905292a14381a251215095a893a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2228_checked : box17503_15_gram2228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2227_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2228_run (by decide +kernel)

private def box17503_15_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2227_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2229_run0 : Option (Grid 11) := box17503_15_gram2229_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2229_run0_eq : (box17503_15_gram2227_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a891a851a850a8a94384a140a1a381a081)) = box17503_15_gram2229_run0 := by decide +kernel

private def box17503_15_gram2229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2229_run0.bind (run row17503Orientation.signs 6 0x8490905292a1a251215095a8))).map Grid.toRows)
private def box17503_15_gram2229_run8 : Option (Grid 11) := box17503_15_gram2229_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2229_run8_eq : (box17503_15_gram2229_run0.bind (run row17503Orientation.signs 6 0x8490905292a1a251215095a8)) = box17503_15_gram2229_run8 := by decide +kernel

private theorem box17503_15_gram2229_run : box17503_15_gram2227_right.bind (run row17503Orientation.signs 14 0x8490905292a1a251215095a891a851a850a8a94384a140a1a381a081) = box17503_15_gram2229_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8490905292a1a251215095a891a851a850a8a94384a140a1a381a081 box17503_15_gram2229_run0_eq (box17503_15_gram2229_run8_eq)

def box17503_15_gram2229 : Tree 11 := .close 14 0x8490905292a1a251215095a891a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2229_checked : box17503_15_gram2229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2227_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2229_run (by decide +kernel)

def box17503_15_gram2227 : Tree 11 := .split 10 0x93a8a943954354a1438193a853a851a884a1a381 8 10 (-47612569446528) box17503_15_gram2228 box17503_15_gram2229
private theorem box17503_15_gram2227_checked : box17503_15_gram2227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2223_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2227_run box17503_15_gram2227_left_eq box17503_15_gram2227_right_eq box17503_15_gram2228_checked box17503_15_gram2229_checked

def box17503_15_gram2223 : Tree 11 := .split 1 0x8031 1 10 (133563052548788) box17503_15_gram2224 box17503_15_gram2227
private theorem box17503_15_gram2223_checked : box17503_15_gram2223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2222_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2223_run box17503_15_gram2223_left_eq box17503_15_gram2223_right_eq box17503_15_gram2224_checked box17503_15_gram2227_checked

private def box17503_15_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2222_right.bind (run row17503Orientation.signs 8 0x954393a8a94354a1438193a853a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram2230_run0 : Option (Grid 11) := box17503_15_gram2230_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2230_run0_eq : (box17503_15_gram2222_right.bind (run row17503Orientation.signs 8 0x954393a8a94354a1438193a853a851a884a1a3818031)) = box17503_15_gram2230_run0 := by decide +kernel

private def box17503_15_gram2230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2230_run0.bind (run row17503Orientation.signs 3 0x954393a8a943))).map Grid.toRows)
private def box17503_15_gram2230_run8 : Option (Grid 11) := box17503_15_gram2230_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2230_run8_eq : (box17503_15_gram2230_run0.bind (run row17503Orientation.signs 3 0x954393a8a943)) = box17503_15_gram2230_run8 := by decide +kernel

private theorem box17503_15_gram2230_run : box17503_15_gram2222_right.bind (run row17503Orientation.signs 11 0x954393a8a94354a1438193a853a851a884a1a3818031) = box17503_15_gram2230_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954393a8a94354a1438193a853a851a884a1a3818031 box17503_15_gram2230_run0_eq (box17503_15_gram2230_run8_eq)

private def box17503_15_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2230_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2230_left : Option (Grid 11) := box17503_15_gram2230_leftRows.map Grid.ofRows
private theorem box17503_15_gram2230_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2230_run8 0 0 1 10 (133563052548788) false = box17503_15_gram2230_left := by decide +kernel

private def box17503_15_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2230_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2230_right : Option (Grid 11) := box17503_15_gram2230_rightRows.map Grid.ofRows
private theorem box17503_15_gram2230_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2230_run8 0 0 1 10 (133563052548788) true = box17503_15_gram2230_right := by decide +kernel

private def box17503_15_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2230_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94354a1438184a1a381))).map Grid.toRows)
private def box17503_15_gram2231_run0 : Option (Grid 11) := box17503_15_gram2231_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2231_run0_eq : (box17503_15_gram2230_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94354a1438184a1a381)) = box17503_15_gram2231_run0 := by decide +kernel

private theorem box17503_15_gram2231_run : box17503_15_gram2230_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94354a1438184a1a381) = box17503_15_gram2231_run0 :=
  box17503_15_gram2231_run0_eq

private def box17503_15_gram2231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2231_run0 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2231_left : Option (Grid 11) := box17503_15_gram2231_leftRows.map Grid.ofRows
private theorem box17503_15_gram2231_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2231_run0 0 0 8 10 (-47612569446528) false = box17503_15_gram2231_left := by decide +kernel

private def box17503_15_gram2231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2231_run0 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2231_right : Option (Grid 11) := box17503_15_gram2231_rightRows.map Grid.ofRows
private theorem box17503_15_gram2231_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2231_run0 0 0 8 10 (-47612569446528) true = box17503_15_gram2231_right := by decide +kernel

private def box17503_15_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2231_left.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2232_run0 : Option (Grid 11) := box17503_15_gram2232_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run0_eq : (box17503_15_gram2231_left.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram2232_run0 := by decide +kernel

private def box17503_15_gram2232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a8))).map Grid.toRows)
private def box17503_15_gram2232_run8 : Option (Grid 11) := box17503_15_gram2232_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run8_eq : (box17503_15_gram2232_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a8)) = box17503_15_gram2232_run8 := by decide +kernel

private def box17503_15_gram2232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a9439243))).map Grid.toRows)
private def box17503_15_gram2232_run16 : Option (Grid 11) := box17503_15_gram2232_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run16_eq : (box17503_15_gram2232_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a9439243)) = box17503_15_gram2232_run16 := by decide +kernel

private def box17503_15_gram2232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a0849040988295))).map Grid.toRows)
private def box17503_15_gram2232_run24 : Option (Grid 11) := box17503_15_gram2232_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run24_eq : (box17503_15_gram2232_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a0849040988295)) = box17503_15_gram2232_run24 := by decide +kernel

private def box17503_15_gram2232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a9439043))).map Grid.toRows)
private def box17503_15_gram2232_run32 : Option (Grid 11) := box17503_15_gram2232_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run32_eq : (box17503_15_gram2232_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a9439043)) = box17503_15_gram2232_run32 := by decide +kernel

private def box17503_15_gram2232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a084909180))).map Grid.toRows)
private def box17503_15_gram2232_run40 : Option (Grid 11) := box17503_15_gram2232_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run40_eq : (box17503_15_gram2232_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a084909180)) = box17503_15_gram2232_run40 := by decide +kernel

private def box17503_15_gram2232_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184))).map Grid.toRows)
private def box17503_15_gram2232_run48 : Option (Grid 11) := box17503_15_gram2232_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run48_eq : (box17503_15_gram2232_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184)) = box17503_15_gram2232_run48 := by decide +kernel

private def box17503_15_gram2232_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run48.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0))).map Grid.toRows)
private def box17503_15_gram2232_run56 : Option (Grid 11) := box17503_15_gram2232_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run56_eq : (box17503_15_gram2232_run48.bind (run row17503Orientation.signs 8 0x205442935043509292a142a150a1a251a941a041904121a0)) = box17503_15_gram2232_run56 := by decide +kernel

private def box17503_15_gram2232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2232_run56.bind (run row17503Orientation.signs 4 0x2054429350435092))).map Grid.toRows)
private def box17503_15_gram2232_run64 : Option (Grid 11) := box17503_15_gram2232_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2232_run64_eq : (box17503_15_gram2232_run56.bind (run row17503Orientation.signs 4 0x2054429350435092)) = box17503_15_gram2232_run64 := by decide +kernel

private theorem box17503_15_gram2232_run : box17503_15_gram2231_left.bind (run row17503Orientation.signs 68 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a853a851a850a8a94384a140a1a381a081) = box17503_15_gram2232_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a853a851a850a8a94384a140a1a381a081 box17503_15_gram2232_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a8 box17503_15_gram2232_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a9439243 box17503_15_gram2232_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a0849040988295 box17503_15_gram2232_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a9439043 box17503_15_gram2232_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a084909180 box17503_15_gram2232_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184 box17503_15_gram2232_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935043509292a142a150a1a251a941a041904121a0 box17503_15_gram2232_run56_eq (box17503_15_gram2232_run64_eq))))))))

def box17503_15_gram2232 : Tree 11 := .close 68 0x205442935043509292a142a150a1a251a941a041904121a0a98091404310321093a84098a2859184905292a1a251a941a04121a0849091809130a31095a850a840989184a943904390524381a251a04121a084904098829592859052a25182a021a095a8a943924354a192a14381a25142515031215093a853a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2232_checked : box17503_15_gram2232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2231_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2232_run (by decide +kernel)

private def box17503_15_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2231_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2233_run0 : Option (Grid 11) := box17503_15_gram2233_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2233_run0_eq : (box17503_15_gram2231_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2233_run0 := by decide +kernel

private def box17503_15_gram2233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2233_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram2233_run8 : Option (Grid 11) := box17503_15_gram2233_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2233_run8_eq : (box17503_15_gram2233_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a8)) = box17503_15_gram2233_run8 := by decide +kernel

private def box17503_15_gram2233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2233_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a94390439052))).map Grid.toRows)
private def box17503_15_gram2233_run16 : Option (Grid 11) := box17503_15_gram2233_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2233_run16_eq : (box17503_15_gram2233_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a94390439052)) = box17503_15_gram2233_run16 := by decide +kernel

private def box17503_15_gram2233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2233_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a9809180))).map Grid.toRows)
private def box17503_15_gram2233_run24 : Option (Grid 11) := box17503_15_gram2233_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2233_run24_eq : (box17503_15_gram2233_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a9809180)) = box17503_15_gram2233_run24 := by decide +kernel

private def box17503_15_gram2233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2233_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a9849052))).map Grid.toRows)
private def box17503_15_gram2233_run32 : Option (Grid 11) := box17503_15_gram2233_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2233_run32_eq : (box17503_15_gram2233_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840988094a9849052)) = box17503_15_gram2233_run32 := by decide +kernel

private theorem box17503_15_gram2233_run : box17503_15_gram2231_right.bind (run row17503Orientation.signs 40 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram2233_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_15_gram2233_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a8 box17503_15_gram2233_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a94390439052 box17503_15_gram2233_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a9809180 box17503_15_gram2233_run24_eq (box17503_15_gram2233_run32_eq))))

def box17503_15_gram2233 : Tree 11 := .close 40 0xa84084304310a09840988094a984905292a150a1a251a941a0418490a98091802150913095a850984098a9439043905292a1a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2233_checked : box17503_15_gram2233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2231_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2233_run (by decide +kernel)

def box17503_15_gram2231 : Tree 11 := .split 8 0x93a8a94393a8a94354a1438184a1a381 8 10 (-47612569446528) box17503_15_gram2232 box17503_15_gram2233
private theorem box17503_15_gram2231_checked : box17503_15_gram2231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2230_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2231_run box17503_15_gram2231_left_eq box17503_15_gram2231_right_eq box17503_15_gram2232_checked box17503_15_gram2233_checked

private def box17503_15_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2230_right.bind (run row17503Orientation.signs 8 0x93a8a9434381503151a891a451a484a1a381))).map Grid.toRows)
private def box17503_15_gram2234_run0 : Option (Grid 11) := box17503_15_gram2234_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2234_run0_eq : (box17503_15_gram2230_right.bind (run row17503Orientation.signs 8 0x93a8a9434381503151a891a451a484a1a381)) = box17503_15_gram2234_run0 := by decide +kernel

private def box17503_15_gram2234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2234_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_15_gram2234_run8 : Option (Grid 11) := box17503_15_gram2234_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2234_run8_eq : (box17503_15_gram2234_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_15_gram2234_run8 := by decide +kernel

private theorem box17503_15_gram2234_run : box17503_15_gram2230_right.bind (run row17503Orientation.signs 9 0x93a8a9434381503151a891a451a484a1a381) = box17503_15_gram2234_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a9434381503151a891a451a484a1a381 box17503_15_gram2234_run0_eq (box17503_15_gram2234_run8_eq)

private def box17503_15_gram2234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2234_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2234_left : Option (Grid 11) := box17503_15_gram2234_leftRows.map Grid.ofRows
private theorem box17503_15_gram2234_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2234_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2234_left := by decide +kernel

private def box17503_15_gram2234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2234_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2234_right : Option (Grid 11) := box17503_15_gram2234_rightRows.map Grid.ofRows
private theorem box17503_15_gram2234_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2234_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2234_right := by decide +kernel

private def box17503_15_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2234_left.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2235_run0 : Option (Grid 11) := box17503_15_gram2235_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run0_eq : (box17503_15_gram2234_left.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram2235_run0 := by decide +kernel

private def box17503_15_gram2235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a8))).map Grid.toRows)
private def box17503_15_gram2235_run8 : Option (Grid 11) := box17503_15_gram2235_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run8_eq : (box17503_15_gram2235_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a8)) = box17503_15_gram2235_run8 := by decide +kernel

private def box17503_15_gram2235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a943))).map Grid.toRows)
private def box17503_15_gram2235_run16 : Option (Grid 11) := box17503_15_gram2235_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run16_eq : (box17503_15_gram2235_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a943)) = box17503_15_gram2235_run16 := by decide +kernel

private def box17503_15_gram2235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052))).map Grid.toRows)
private def box17503_15_gram2235_run24 : Option (Grid 11) := box17503_15_gram2235_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run24_eq : (box17503_15_gram2235_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052)) = box17503_15_gram2235_run24 := by decide +kernel

private def box17503_15_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a0))).map Grid.toRows)
private def box17503_15_gram2235_run32 : Option (Grid 11) := box17503_15_gram2235_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run32_eq : (box17503_15_gram2235_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a0)) = box17503_15_gram2235_run32 := by decide +kernel

private def box17503_15_gram2235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490918042103210))).map Grid.toRows)
private def box17503_15_gram2235_run40 : Option (Grid 11) := box17503_15_gram2235_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run40_eq : (box17503_15_gram2235_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a25121a08490918042103210)) = box17503_15_gram2235_run40 := by decide +kernel

private def box17503_15_gram2235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2235_run40.bind (run row17503Orientation.signs 4 0x3120325421544293))).map Grid.toRows)
private def box17503_15_gram2235_run48 : Option (Grid 11) := box17503_15_gram2235_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2235_run48_eq : (box17503_15_gram2235_run40.bind (run row17503Orientation.signs 4 0x3120325421544293)) = box17503_15_gram2235_run48 := by decide +kernel

private theorem box17503_15_gram2235_run : box17503_15_gram2234_left.bind (run row17503Orientation.signs 52 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081) = box17503_15_gram2235_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081 box17503_15_gram2235_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a8 box17503_15_gram2235_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a943 box17503_15_gram2235_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052 box17503_15_gram2235_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a0 box17503_15_gram2235_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x312032542154429392a14381a25121a08490918042103210 box17503_15_gram2235_run40_eq (box17503_15_gram2235_run48_eq))))))

def box17503_15_gram2235 : Tree 11 := .close 52 0x312032542154429392a14381a25121a0849091804210321093a84098a285905292a1a941a04121a091809130509840988295a28590439052a25121a095a893a892a882a58295a94354a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2235_checked : box17503_15_gram2235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2234_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2235_run (by decide +kernel)

private def box17503_15_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2234_right.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2236_run0 : Option (Grid 11) := box17503_15_gram2236_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2236_run0_eq : (box17503_15_gram2234_right.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_15_gram2236_run0 := by decide +kernel

private def box17503_15_gram2236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2236_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2236_run8 : Option (Grid 11) := box17503_15_gram2236_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2236_run8_eq : (box17503_15_gram2236_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a8)) = box17503_15_gram2236_run8 := by decide +kernel

private def box17503_15_gram2236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2236_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a94390439052))).map Grid.toRows)
private def box17503_15_gram2236_run16 : Option (Grid 11) := box17503_15_gram2236_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2236_run16_eq : (box17503_15_gram2236_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a94390439052)) = box17503_15_gram2236_run16 := by decide +kernel

private def box17503_15_gram2236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2236_run16.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a041))).map Grid.toRows)
private def box17503_15_gram2236_run24 : Option (Grid 11) := box17503_15_gram2236_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2236_run24_eq : (box17503_15_gram2236_run16.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a041)) = box17503_15_gram2236_run24 := by decide +kernel

private def box17503_15_gram2236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2236_run24.bind (run row17503Orientation.signs 2 0x84304310))).map Grid.toRows)
private def box17503_15_gram2236_run32 : Option (Grid 11) := box17503_15_gram2236_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2236_run32_eq : (box17503_15_gram2236_run24.bind (run row17503Orientation.signs 2 0x84304310)) = box17503_15_gram2236_run32 := by decide +kernel

private theorem box17503_15_gram2236_run : box17503_15_gram2234_right.bind (run row17503Orientation.signs 34 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_15_gram2236_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_15_gram2236_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a8 box17503_15_gram2236_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a94390439052 box17503_15_gram2236_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8430431040988094905292a150a1a251a941a041 box17503_15_gram2236_run24_eq (box17503_15_gram2236_run32_eq))))

def box17503_15_gram2236 : Tree 11 := .close 34 0x8430431040988094905292a150a1a251a941a0412150913095a850984098a9439043905292a14381a2515031215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2236_checked : box17503_15_gram2236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2234_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2236_run (by decide +kernel)

def box17503_15_gram2234 : Tree 11 := .split 9 0x93a8a9434381503151a891a451a484a1a381 8 10 (-47612569446528) box17503_15_gram2235 box17503_15_gram2236
private theorem box17503_15_gram2234_checked : box17503_15_gram2234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2230_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2234_run box17503_15_gram2234_left_eq box17503_15_gram2234_right_eq box17503_15_gram2235_checked box17503_15_gram2236_checked

def box17503_15_gram2230 : Tree 11 := .split 11 0x954393a8a94354a1438193a853a851a884a1a3818031 1 10 (133563052548788) box17503_15_gram2231 box17503_15_gram2234
private theorem box17503_15_gram2230_checked : box17503_15_gram2230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2222_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2230_run box17503_15_gram2230_left_eq box17503_15_gram2230_right_eq box17503_15_gram2231_checked box17503_15_gram2234_checked

def box17503_15_gram2222 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (189161105121101) box17503_15_gram2223 box17503_15_gram2230
private theorem box17503_15_gram2222_checked : box17503_15_gram2222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2221_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2222_run box17503_15_gram2222_left_eq box17503_15_gram2222_right_eq box17503_15_gram2223_checked box17503_15_gram2230_checked

private theorem box17503_15_gram2237_run : box17503_15_gram2221_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2221_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2221_right

private def box17503_15_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2221_right 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2237_left : Option (Grid 11) := box17503_15_gram2237_leftRows.map Grid.ofRows
private theorem box17503_15_gram2237_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2221_right 0 0 1 8 (189161105121101) false = box17503_15_gram2237_left := by decide +kernel

private def box17503_15_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2221_right 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2237_right : Option (Grid 11) := box17503_15_gram2237_rightRows.map Grid.ofRows
private theorem box17503_15_gram2237_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2221_right 0 0 1 8 (189161105121101) true = box17503_15_gram2237_right := by decide +kernel

private def box17503_15_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2237_left.bind (run row17503Orientation.signs 5 0x93819031918393818031))).map Grid.toRows)
private def box17503_15_gram2238_run0 : Option (Grid 11) := box17503_15_gram2238_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2238_run0_eq : (box17503_15_gram2237_left.bind (run row17503Orientation.signs 5 0x93819031918393818031)) = box17503_15_gram2238_run0 := by decide +kernel

private theorem box17503_15_gram2238_run : box17503_15_gram2237_left.bind (run row17503Orientation.signs 5 0x93819031918393818031) = box17503_15_gram2238_run0 :=
  box17503_15_gram2238_run0_eq

private def box17503_15_gram2238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2238_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2238_left : Option (Grid 11) := box17503_15_gram2238_leftRows.map Grid.ofRows
private theorem box17503_15_gram2238_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2238_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2238_left := by decide +kernel

private def box17503_15_gram2238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2238_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2238_right : Option (Grid 11) := box17503_15_gram2238_rightRows.map Grid.ofRows
private theorem box17503_15_gram2238_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2238_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2238_right := by decide +kernel

private def box17503_15_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2238_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918484a1a381))).map Grid.toRows)
private def box17503_15_gram2239_run0 : Option (Grid 11) := box17503_15_gram2239_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2239_run0_eq : (box17503_15_gram2238_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918484a1a381)) = box17503_15_gram2239_run0 := by decide +kernel

private def box17503_15_gram2239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2239_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_15_gram2239_run8 : Option (Grid 11) := box17503_15_gram2239_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2239_run8_eq : (box17503_15_gram2239_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_15_gram2239_run8 := by decide +kernel

private theorem box17503_15_gram2239_run : box17503_15_gram2238_left.bind (run row17503Orientation.signs 9 0x918393a8a941918393a8a941918484a1a381) = box17503_15_gram2239_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918484a1a381 box17503_15_gram2239_run0_eq (box17503_15_gram2239_run8_eq)

private def box17503_15_gram2239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2239_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2239_left : Option (Grid 11) := box17503_15_gram2239_leftRows.map Grid.ofRows
private theorem box17503_15_gram2239_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2239_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2239_left := by decide +kernel

private def box17503_15_gram2239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2239_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2239_right : Option (Grid 11) := box17503_15_gram2239_rightRows.map Grid.ofRows
private theorem box17503_15_gram2239_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2239_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2239_right := by decide +kernel

private def box17503_15_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2239_left.bind (run row17503Orientation.signs 8 0x84909052928582a095a8a943954354a14381a251215093a853a851a890a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2240_run0 : Option (Grid 11) := box17503_15_gram2240_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2240_run0_eq : (box17503_15_gram2239_left.bind (run row17503Orientation.signs 8 0x84909052928582a095a8a943954354a14381a251215093a853a851a890a850a884a140a1a381a081a941)) = box17503_15_gram2240_run0 := by decide +kernel

private def box17503_15_gram2240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2240_run0.bind (run row17503Orientation.signs 8 0x84909052928582a095a8a943954354a14381a251215093a853a8))).map Grid.toRows)
private def box17503_15_gram2240_run8 : Option (Grid 11) := box17503_15_gram2240_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2240_run8_eq : (box17503_15_gram2240_run0.bind (run row17503Orientation.signs 8 0x84909052928582a095a8a943954354a14381a251215093a853a8)) = box17503_15_gram2240_run8 := by decide +kernel

private def box17503_15_gram2240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2240_run8.bind (run row17503Orientation.signs 5 0x84909052928582a095a8))).map Grid.toRows)
private def box17503_15_gram2240_run16 : Option (Grid 11) := box17503_15_gram2240_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2240_run16_eq : (box17503_15_gram2240_run8.bind (run row17503Orientation.signs 5 0x84909052928582a095a8)) = box17503_15_gram2240_run16 := by decide +kernel

private theorem box17503_15_gram2240_run : box17503_15_gram2239_left.bind (run row17503Orientation.signs 21 0x84909052928582a095a8a943954354a14381a251215093a853a851a890a850a884a140a1a381a081a941) = box17503_15_gram2240_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84909052928582a095a8a943954354a14381a251215093a853a851a890a850a884a140a1a381a081a941 box17503_15_gram2240_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84909052928582a095a8a943954354a14381a251215093a853a8 box17503_15_gram2240_run8_eq (box17503_15_gram2240_run16_eq))

def box17503_15_gram2240 : Tree 11 := .close 21 0x84909052928582a095a8a943954354a14381a251215093a853a851a890a850a884a140a1a381a081a941
private theorem box17503_15_gram2240_checked : box17503_15_gram2240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2239_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2240_run (by decide +kernel)

private def box17503_15_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2239_right.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a850a8918487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2241_run0 : Option (Grid 11) := box17503_15_gram2241_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run0_eq : (box17503_15_gram2239_right.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a850a8918487a384a140a1a381a081a941)) = box17503_15_gram2241_run0 := by decide +kernel

private def box17503_15_gram2241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a8))).map Grid.toRows)
private def box17503_15_gram2241_run8 : Option (Grid 11) := box17503_15_gram2241_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run8_eq : (box17503_15_gram2241_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a8)) = box17503_15_gram2241_run8 := by decide +kernel

private def box17503_15_gram2241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a1))).map Grid.toRows)
private def box17503_15_gram2241_run16 : Option (Grid 11) := box17503_15_gram2241_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run16_eq : (box17503_15_gram2241_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a1)) = box17503_15_gram2241_run16 := by decide +kernel

private def box17503_15_gram2241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8))).map Grid.toRows)
private def box17503_15_gram2241_run24 : Option (Grid 11) := box17503_15_gram2241_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run24_eq : (box17503_15_gram2241_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8)) = box17503_15_gram2241_run24 := by decide +kernel

private def box17503_15_gram2241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a28592856072))).map Grid.toRows)
private def box17503_15_gram2241_run32 : Option (Grid 11) := box17503_15_gram2241_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run32_eq : (box17503_15_gram2241_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a28592856072)) = box17503_15_gram2241_run32 := by decide +kernel

private def box17503_15_gram2241_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run32.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a9809285))).map Grid.toRows)
private def box17503_15_gram2241_run40 : Option (Grid 11) := box17503_15_gram2241_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run40_eq : (box17503_15_gram2241_run32.bind (run row17503Orientation.signs 8 0x8094905250a140a19251a04195a8409891a490628490a9809285)) = box17503_15_gram2241_run40 := by decide +kernel

private def box17503_15_gram2241_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2241_run40.bind (run row17503Orientation.signs 5 0x8094905250a140a19251))).map Grid.toRows)
private def box17503_15_gram2241_run48 : Option (Grid 11) := box17503_15_gram2241_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2241_run48_eq : (box17503_15_gram2241_run40.bind (run row17503Orientation.signs 5 0x8094905250a140a19251)) = box17503_15_gram2241_run48 := by decide +kernel

private theorem box17503_15_gram2241_run : box17503_15_gram2239_right.bind (run row17503Orientation.signs 53 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a850a8918487a384a140a1a381a081a941) = box17503_15_gram2241_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a850a8918487a384a140a1a381a081a941 box17503_15_gram2241_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a8 box17503_15_gram2241_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a1 box17503_15_gram2241_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8 box17503_15_gram2241_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a28592856072 box17503_15_gram2241_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a140a19251a04195a8409891a490628490a9809285 box17503_15_gram2241_run40_eq (box17503_15_gram2241_run48_eq))))))

def box17503_15_gram2241 : Tree 11 := .close 53 0x8094905250a140a19251a04195a8409891a490628490a98092856072906282a090a87296a2859285607282a097a87296a2859285a94182a097a8a2859183a94182a093a89183954354a14381a251a941215093a853a851a870a850a8918487a384a140a1a381a081a941
private theorem box17503_15_gram2241_checked : box17503_15_gram2241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2239_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2241_run (by decide +kernel)

def box17503_15_gram2239 : Tree 11 := .split 9 0x918393a8a941918393a8a941918484a1a381 8 10 (-35333929003348) box17503_15_gram2240 box17503_15_gram2241
private theorem box17503_15_gram2239_checked : box17503_15_gram2239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2238_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2239_run box17503_15_gram2239_left_eq box17503_15_gram2239_right_eq box17503_15_gram2240_checked box17503_15_gram2241_checked

private def box17503_15_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2238_right.bind (run row17503Orientation.signs 8 0x93a8a94393a84381a941918484a1a381))).map Grid.toRows)
private def box17503_15_gram2242_run0 : Option (Grid 11) := box17503_15_gram2242_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2242_run0_eq : (box17503_15_gram2238_right.bind (run row17503Orientation.signs 8 0x93a8a94393a84381a941918484a1a381)) = box17503_15_gram2242_run0 := by decide +kernel

private theorem box17503_15_gram2242_run : box17503_15_gram2238_right.bind (run row17503Orientation.signs 8 0x93a8a94393a84381a941918484a1a381) = box17503_15_gram2242_run0 :=
  box17503_15_gram2242_run0_eq

private def box17503_15_gram2242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2242_run0 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2242_left : Option (Grid 11) := box17503_15_gram2242_leftRows.map Grid.ofRows
private theorem box17503_15_gram2242_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2242_run0 0 0 8 10 (-35333929003348) false = box17503_15_gram2242_left := by decide +kernel

private def box17503_15_gram2242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2242_run0 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2242_right : Option (Grid 11) := box17503_15_gram2242_rightRows.map Grid.ofRows
private theorem box17503_15_gram2242_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2242_run0 0 0 8 10 (-35333929003348) true = box17503_15_gram2242_right := by decide +kernel

private def box17503_15_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2242_left.bind (run row17503Orientation.signs 8 0xa8418490905292a195a89183a943954354a14381a25193a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2243_run0 : Option (Grid 11) := box17503_15_gram2243_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2243_run0_eq : (box17503_15_gram2242_left.bind (run row17503Orientation.signs 8 0xa8418490905292a195a89183a943954354a14381a25193a853a851a850a884a140a1a381a081)) = box17503_15_gram2243_run0 := by decide +kernel

private def box17503_15_gram2243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2243_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a195a89183a943954354a14381a251))).map Grid.toRows)
private def box17503_15_gram2243_run8 : Option (Grid 11) := box17503_15_gram2243_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2243_run8_eq : (box17503_15_gram2243_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a195a89183a943954354a14381a251)) = box17503_15_gram2243_run8 := by decide +kernel

private def box17503_15_gram2243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2243_run8.bind (run row17503Orientation.signs 3 0xa84184909052))).map Grid.toRows)
private def box17503_15_gram2243_run16 : Option (Grid 11) := box17503_15_gram2243_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2243_run16_eq : (box17503_15_gram2243_run8.bind (run row17503Orientation.signs 3 0xa84184909052)) = box17503_15_gram2243_run16 := by decide +kernel

private theorem box17503_15_gram2243_run : box17503_15_gram2242_left.bind (run row17503Orientation.signs 19 0xa8418490905292a195a89183a943954354a14381a25193a853a851a850a884a140a1a381a081) = box17503_15_gram2243_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa8418490905292a195a89183a943954354a14381a25193a853a851a850a884a140a1a381a081 box17503_15_gram2243_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa8418490905292a195a89183a943954354a14381a251 box17503_15_gram2243_run8_eq (box17503_15_gram2243_run16_eq))

def box17503_15_gram2243 : Tree 11 := .close 19 0xa8418490905292a195a89183a943954354a14381a25193a853a851a850a884a140a1a381a081
private theorem box17503_15_gram2243_checked : box17503_15_gram2243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2242_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2243_run (by decide +kernel)

private def box17503_15_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2242_right.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a853a851a850a89184a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2244_run0 : Option (Grid 11) := box17503_15_gram2244_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2244_run0_eq : (box17503_15_gram2242_right.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a853a851a850a89184a94384a1a381a081)) = box17503_15_gram2244_run0 := by decide +kernel

private def box17503_15_gram2244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2244_run0.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a8))).map Grid.toRows)
private def box17503_15_gram2244_run8 : Option (Grid 11) := box17503_15_gram2244_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2244_run8_eq : (box17503_15_gram2244_run0.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a8)) = box17503_15_gram2244_run8 := by decide +kernel

private def box17503_15_gram2244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2244_run8.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a8))).map Grid.toRows)
private def box17503_15_gram2244_run16 : Option (Grid 11) := box17503_15_gram2244_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2244_run16_eq : (box17503_15_gram2244_run8.bind (run row17503Orientation.signs 8 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a8)) = box17503_15_gram2244_run16 := by decide +kernel

private def box17503_15_gram2244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2244_run16.bind (run row17503Orientation.signs 6 0xa8418490905240a1a04195a8))).map Grid.toRows)
private def box17503_15_gram2244_run24 : Option (Grid 11) := box17503_15_gram2244_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2244_run24_eq : (box17503_15_gram2244_run16.bind (run row17503Orientation.signs 6 0xa8418490905240a1a04195a8)) = box17503_15_gram2244_run24 := by decide +kernel

private theorem box17503_15_gram2244_run : box17503_15_gram2242_right.bind (run row17503Orientation.signs 30 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a853a851a850a89184a94384a1a381a081) = box17503_15_gram2244_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a853a851a850a89184a94384a1a381a081 box17503_15_gram2244_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a8 box17503_15_gram2244_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a8 box17503_15_gram2244_run16_eq (box17503_15_gram2244_run24_eq)))

def box17503_15_gram2244 : Tree 11 := .close 30 0xa8418490905240a1a04195a890a840989285905292a1a94182a095a89183a943954354a14381a251215093a853a851a850a89184a94384a1a381a081
private theorem box17503_15_gram2244_checked : box17503_15_gram2244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2242_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2244_run (by decide +kernel)

def box17503_15_gram2242 : Tree 11 := .split 8 0x93a8a94393a84381a941918484a1a381 8 10 (-35333929003348) box17503_15_gram2243 box17503_15_gram2244
private theorem box17503_15_gram2242_checked : box17503_15_gram2242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2238_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2242_run box17503_15_gram2242_left_eq box17503_15_gram2242_right_eq box17503_15_gram2243_checked box17503_15_gram2244_checked

def box17503_15_gram2238 : Tree 11 := .split 5 0x93819031918393818031 1 10 (133563052548788) box17503_15_gram2239 box17503_15_gram2242
private theorem box17503_15_gram2238_checked : box17503_15_gram2238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2237_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2238_run box17503_15_gram2238_left_eq box17503_15_gram2238_right_eq box17503_15_gram2239_checked box17503_15_gram2242_checked

private def box17503_15_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2237_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031))).map Grid.toRows)
private def box17503_15_gram2245_run0 : Option (Grid 11) := box17503_15_gram2245_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2245_run0_eq : (box17503_15_gram2237_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031)) = box17503_15_gram2245_run0 := by decide +kernel

private theorem box17503_15_gram2245_run : box17503_15_gram2237_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031) = box17503_15_gram2245_run0 :=
  box17503_15_gram2245_run0_eq

private def box17503_15_gram2245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2245_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2245_left : Option (Grid 11) := box17503_15_gram2245_leftRows.map Grid.ofRows
private theorem box17503_15_gram2245_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2245_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2245_left := by decide +kernel

private def box17503_15_gram2245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2245_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2245_right : Option (Grid 11) := box17503_15_gram2245_rightRows.map Grid.ofRows
private theorem box17503_15_gram2245_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2245_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2245_right := by decide +kernel

private def box17503_15_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2245_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_15_gram2246_run0 : Option (Grid 11) := box17503_15_gram2246_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2246_run0_eq : (box17503_15_gram2245_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941)) = box17503_15_gram2246_run0 := by decide +kernel

private def box17503_15_gram2246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2246_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1))).map Grid.toRows)
private def box17503_15_gram2246_run8 : Option (Grid 11) := box17503_15_gram2246_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2246_run8_eq : (box17503_15_gram2246_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1)) = box17503_15_gram2246_run8 := by decide +kernel

private def box17503_15_gram2246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2246_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_15_gram2246_run16 : Option (Grid 11) := box17503_15_gram2246_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2246_run16_eq : (box17503_15_gram2246_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_15_gram2246_run16 := by decide +kernel

private theorem box17503_15_gram2246_run : box17503_15_gram2245_left.bind (run row17503Orientation.signs 18 0x93a8a941918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941) = box17503_15_gram2246_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a941918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941 box17503_15_gram2246_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a941918393a8a941918354a1 box17503_15_gram2246_run8_eq (box17503_15_gram2246_run16_eq))

private def box17503_15_gram2246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2246_run16 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2246_left : Option (Grid 11) := box17503_15_gram2246_leftRows.map Grid.ofRows
private theorem box17503_15_gram2246_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2246_run16 0 0 8 10 (-35333929003348) false = box17503_15_gram2246_left := by decide +kernel

private def box17503_15_gram2246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2246_run16 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2246_right : Option (Grid 11) := box17503_15_gram2246_rightRows.map Grid.ofRows
private theorem box17503_15_gram2246_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2246_run16 0 0 8 10 (-35333929003348) true = box17503_15_gram2246_right := by decide +kernel

private def box17503_15_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2246_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a851a890a850a8954384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2247_run0 : Option (Grid 11) := box17503_15_gram2247_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2247_run0_eq : (box17503_15_gram2246_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a851a890a850a8954384a140a1a381a081)) = box17503_15_gram2247_run0 := by decide +kernel

private def box17503_15_gram2247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2247_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a8))).map Grid.toRows)
private def box17503_15_gram2247_run8 : Option (Grid 11) := box17503_15_gram2247_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2247_run8_eq : (box17503_15_gram2247_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a8)) = box17503_15_gram2247_run8 := by decide +kernel

private def box17503_15_gram2247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2247_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a8))).map Grid.toRows)
private def box17503_15_gram2247_run16 : Option (Grid 11) := box17503_15_gram2247_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2247_run16_eq : (box17503_15_gram2247_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a041849095a8)) = box17503_15_gram2247_run16 := by decide +kernel

private theorem box17503_15_gram2247_run : box17503_15_gram2246_left.bind (run row17503Orientation.signs 24 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a851a890a850a8954384a140a1a381a081) = box17503_15_gram2247_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a851a890a850a8954384a140a1a381a081 box17503_15_gram2247_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a8 box17503_15_gram2247_run8_eq (box17503_15_gram2247_run16_eq))

def box17503_15_gram2247 : Tree 11 := .close 24 0x8094905292a150a140a1a041849095a84098a943905292a14381a251215095a851a890a850a8954384a140a1a381a081
private theorem box17503_15_gram2247_checked : box17503_15_gram2247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2246_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2247_run (by decide +kernel)

private def box17503_15_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2246_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a853a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2248_run0 : Option (Grid 11) := box17503_15_gram2248_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2248_run0_eq : (box17503_15_gram2246_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a853a850a89184918384a140a1a381a081)) = box17503_15_gram2248_run0 := by decide +kernel

private def box17503_15_gram2248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2248_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a8))).map Grid.toRows)
private def box17503_15_gram2248_run8 : Option (Grid 11) := box17503_15_gram2248_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2248_run8_eq : (box17503_15_gram2248_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a8)) = box17503_15_gram2248_run8 := by decide +kernel

private def box17503_15_gram2248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2248_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1))).map Grid.toRows)
private def box17503_15_gram2248_run16 : Option (Grid 11) := box17503_15_gram2248_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2248_run16_eq : (box17503_15_gram2248_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a84098905292a1)) = box17503_15_gram2248_run16 := by decide +kernel

private def box17503_15_gram2248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2248_run16.bind (run row17503Orientation.signs 3 0x9084905250a1))).map Grid.toRows)
private def box17503_15_gram2248_run24 : Option (Grid 11) := box17503_15_gram2248_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2248_run24_eq : (box17503_15_gram2248_run16.bind (run row17503Orientation.signs 3 0x9084905250a1)) = box17503_15_gram2248_run24 := by decide +kernel

private theorem box17503_15_gram2248_run : box17503_15_gram2246_right.bind (run row17503Orientation.signs 27 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a853a850a89184918384a140a1a381a081) = box17503_15_gram2248_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a853a850a89184918384a140a1a381a081 box17503_15_gram2248_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a8 box17503_15_gram2248_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9084905250a140a1a041849095a890a84098905292a1 box17503_15_gram2248_run16_eq (box17503_15_gram2248_run24_eq)))

def box17503_15_gram2248 : Tree 11 := .close 27 0x9084905250a140a1a041849095a890a84098905292a1a94195a891839543a251a941215093a853a850a89184918384a140a1a381a081
private theorem box17503_15_gram2248_checked : box17503_15_gram2248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2246_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2248_run (by decide +kernel)

def box17503_15_gram2246 : Tree 11 := .split 18 0x93a8a941918393a8a941918393a8a941918354a1438193a853a851a8918484a1a381a941 8 10 (-35333929003348) box17503_15_gram2247 box17503_15_gram2248
private theorem box17503_15_gram2246_checked : box17503_15_gram2246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2245_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2246_run box17503_15_gram2246_left_eq box17503_15_gram2246_right_eq box17503_15_gram2247_checked box17503_15_gram2248_checked

private def box17503_15_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2245_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a1438193a853a851a890a851a484a1a381a941))).map Grid.toRows)
private def box17503_15_gram2249_run0 : Option (Grid 11) := box17503_15_gram2249_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2249_run0_eq : (box17503_15_gram2245_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a1438193a853a851a890a851a484a1a381a941)) = box17503_15_gram2249_run0 := by decide +kernel

private def box17503_15_gram2249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2249_run0.bind (run row17503Orientation.signs 7 0x93a8a94393a8a943954354a14381))).map Grid.toRows)
private def box17503_15_gram2249_run8 : Option (Grid 11) := box17503_15_gram2249_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2249_run8_eq : (box17503_15_gram2249_run0.bind (run row17503Orientation.signs 7 0x93a8a94393a8a943954354a14381)) = box17503_15_gram2249_run8 := by decide +kernel

private theorem box17503_15_gram2249_run : box17503_15_gram2245_right.bind (run row17503Orientation.signs 15 0x93a8a94393a8a943954354a1438193a853a851a890a851a484a1a381a941) = box17503_15_gram2249_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a94393a8a943954354a1438193a853a851a890a851a484a1a381a941 box17503_15_gram2249_run0_eq (box17503_15_gram2249_run8_eq)

private def box17503_15_gram2249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2249_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2249_left : Option (Grid 11) := box17503_15_gram2249_leftRows.map Grid.ofRows
private theorem box17503_15_gram2249_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2249_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2249_left := by decide +kernel

private def box17503_15_gram2249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2249_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2249_right : Option (Grid 11) := box17503_15_gram2249_rightRows.map Grid.ofRows
private theorem box17503_15_gram2249_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2249_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2249_right := by decide +kernel

private def box17503_15_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2249_left.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2250_run0 : Option (Grid 11) := box17503_15_gram2250_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2250_run0_eq : (box17503_15_gram2249_left.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2250_run0 := by decide +kernel

private def box17503_15_gram2250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2250_run0.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2250_run8 : Option (Grid 11) := box17503_15_gram2250_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2250_run8_eq : (box17503_15_gram2250_run0.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a8)) = box17503_15_gram2250_run8 := by decide +kernel

private def box17503_15_gram2250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2250_run8.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043))).map Grid.toRows)
private def box17503_15_gram2250_run16 : Option (Grid 11) := box17503_15_gram2250_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2250_run16_eq : (box17503_15_gram2250_run8.bind (run row17503Orientation.signs 8 0x9084905250a1a04192a0849040989043)) = box17503_15_gram2250_run16 := by decide +kernel

private theorem box17503_15_gram2250_run : box17503_15_gram2249_left.bind (run row17503Orientation.signs 24 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_15_gram2250_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081 box17503_15_gram2250_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a8 box17503_15_gram2250_run8_eq (box17503_15_gram2250_run16_eq))

def box17503_15_gram2250 : Tree 11 := .close 24 0x9084905250a1a04192a0849040989043905292a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2250_checked : box17503_15_gram2250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2249_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2250_run (by decide +kernel)

private def box17503_15_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2249_right.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2251_run0 : Option (Grid 11) := box17503_15_gram2251_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2251_run0_eq : (box17503_15_gram2249_right.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2251_run0 := by decide +kernel

private def box17503_15_gram2251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2251_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2251_run8 : Option (Grid 11) := box17503_15_gram2251_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2251_run8_eq : (box17503_15_gram2251_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a8)) = box17503_15_gram2251_run8 := by decide +kernel

private def box17503_15_gram2251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2251_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a98021509140913043105098409890439052))).map Grid.toRows)
private def box17503_15_gram2251_run16 : Option (Grid 11) := box17503_15_gram2251_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2251_run16_eq : (box17503_15_gram2251_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a98021509140913043105098409890439052)) = box17503_15_gram2251_run16 := by decide +kernel

private def box17503_15_gram2251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2251_run16.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a980))).map Grid.toRows)
private def box17503_15_gram2251_run24 : Option (Grid 11) := box17503_15_gram2251_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2251_run24_eq : (box17503_15_gram2251_run16.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a9419541a041a980)) = box17503_15_gram2251_run24 := by decide +kernel

private def box17503_15_gram2251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2251_run24.bind (run row17503Orientation.signs 2 0x50435092))).map Grid.toRows)
private def box17503_15_gram2251_run32 : Option (Grid 11) := box17503_15_gram2251_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2251_run32_eq : (box17503_15_gram2251_run24.bind (run row17503Orientation.signs 2 0x50435092)) = box17503_15_gram2251_run32 := by decide +kernel

private theorem box17503_15_gram2251_run : box17503_15_gram2249_right.bind (run row17503Orientation.signs 34 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_15_gram2251_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081 box17503_15_gram2251_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a8 box17503_15_gram2251_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5043509292a190a150a1a251a9419541a041a98021509140913043105098409890439052 box17503_15_gram2251_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5043509292a190a150a1a251a9419541a041a980 box17503_15_gram2251_run24_eq (box17503_15_gram2251_run32_eq))))

def box17503_15_gram2251 : Tree 11 := .close 34 0x5043509292a190a150a1a251a9419541a041a9802150914091304310509840989043905254a192a1a2515031215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2251_checked : box17503_15_gram2251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2249_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2251_run (by decide +kernel)

def box17503_15_gram2249 : Tree 11 := .split 15 0x93a8a94393a8a943954354a1438193a853a851a890a851a484a1a381a941 8 10 (-35333929003348) box17503_15_gram2250 box17503_15_gram2251
private theorem box17503_15_gram2249_checked : box17503_15_gram2249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2245_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2249_run box17503_15_gram2249_left_eq box17503_15_gram2249_right_eq box17503_15_gram2250_checked box17503_15_gram2251_checked

def box17503_15_gram2245 : Tree 11 := .split 6 0x938191a890a440a1a0818031 1 10 (133563052548788) box17503_15_gram2246 box17503_15_gram2249
private theorem box17503_15_gram2245_checked : box17503_15_gram2245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2237_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2245_run box17503_15_gram2245_left_eq box17503_15_gram2245_right_eq box17503_15_gram2246_checked box17503_15_gram2249_checked

def box17503_15_gram2237 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram2238 box17503_15_gram2245
private theorem box17503_15_gram2237_checked : box17503_15_gram2237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2221_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2237_run box17503_15_gram2237_left_eq box17503_15_gram2237_right_eq box17503_15_gram2238_checked box17503_15_gram2245_checked

def box17503_15_gram2221 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram2222 box17503_15_gram2237
theorem box17503_15_gram2221_checked : box17503_15_gram2221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2220_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2221_run box17503_15_gram2221_left_eq box17503_15_gram2221_right_eq box17503_15_gram2222_checked box17503_15_gram2237_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

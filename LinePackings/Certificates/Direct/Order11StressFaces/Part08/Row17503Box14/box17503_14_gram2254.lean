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
private theorem box17503_14_gram2254_run : box17503_14_gram2240_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2240_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2240_right

private def box17503_14_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2240_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2254_left : Option (Grid 11) := box17503_14_gram2254_leftRows.map Grid.ofRows
private theorem box17503_14_gram2254_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2240_right 0 0 1 8 (128795131357800) false = box17503_14_gram2254_left := by decide +kernel

private def box17503_14_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2240_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2254_right : Option (Grid 11) := box17503_14_gram2254_rightRows.map Grid.ofRows
private theorem box17503_14_gram2254_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2240_right 0 0 1 8 (128795131357800) true = box17503_14_gram2254_right := by decide +kernel

private def box17503_14_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2254_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram2255_run0 : Option (Grid 11) := box17503_14_gram2255_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2255_run0_eq : (box17503_14_gram2254_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram2255_run0 := by decide +kernel

private theorem box17503_14_gram2255_run : box17503_14_gram2254_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram2255_run0 :=
  box17503_14_gram2255_run0_eq

private def box17503_14_gram2255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2255_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram2255_left : Option (Grid 11) := box17503_14_gram2255_leftRows.map Grid.ofRows
private theorem box17503_14_gram2255_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2255_run0 0 0 1 10 (188337404563329) false = box17503_14_gram2255_left := by decide +kernel

private def box17503_14_gram2255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2255_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram2255_right : Option (Grid 11) := box17503_14_gram2255_rightRows.map Grid.ofRows
private theorem box17503_14_gram2255_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2255_run0 0 0 1 10 (188337404563329) true = box17503_14_gram2255_right := by decide +kernel

private def box17503_14_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2255_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4))).map Grid.toRows)
private def box17503_14_gram2256_run0 : Option (Grid 11) := box17503_14_gram2256_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2256_run0_eq : (box17503_14_gram2255_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4)) = box17503_14_gram2256_run0 := by decide +kernel

private theorem box17503_14_gram2256_run : box17503_14_gram2255_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4) = box17503_14_gram2256_run0 :=
  box17503_14_gram2256_run0_eq

private def box17503_14_gram2256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2256_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2256_left : Option (Grid 11) := box17503_14_gram2256_leftRows.map Grid.ofRows
private theorem box17503_14_gram2256_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2256_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2256_left := by decide +kernel

private def box17503_14_gram2256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2256_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2256_right : Option (Grid 11) := box17503_14_gram2256_rightRows.map Grid.ofRows
private theorem box17503_14_gram2256_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2256_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2256_right := by decide +kernel

private def box17503_14_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2256_left.bind (run row17503Orientation.signs 4 0x91a454a1a98151a8))).map Grid.toRows)
private def box17503_14_gram2257_run0 : Option (Grid 11) := box17503_14_gram2257_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2257_run0_eq : (box17503_14_gram2256_left.bind (run row17503Orientation.signs 4 0x91a454a1a98151a8)) = box17503_14_gram2257_run0 := by decide +kernel

private theorem box17503_14_gram2257_run : box17503_14_gram2256_left.bind (run row17503Orientation.signs 4 0x91a454a1a98151a8) = box17503_14_gram2257_run0 :=
  box17503_14_gram2257_run0_eq

private def box17503_14_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2257_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2257_left : Option (Grid 11) := box17503_14_gram2257_leftRows.map Grid.ofRows
private theorem box17503_14_gram2257_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2257_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2257_left := by decide +kernel

private def box17503_14_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2257_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2257_right : Option (Grid 11) := box17503_14_gram2257_rightRows.map Grid.ofRows
private theorem box17503_14_gram2257_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2257_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2257_right := by decide +kernel

private def box17503_14_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2257_left.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a851a850a886a787a384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2258_run0 : Option (Grid 11) := box17503_14_gram2258_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2258_run0_eq : (box17503_14_gram2257_left.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a851a850a886a787a384a1a381a0818031)) = box17503_14_gram2258_run0 := by decide +kernel

private def box17503_14_gram2258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2258_run0.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_14_gram2258_run8 : Option (Grid 11) := box17503_14_gram2258_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2258_run8_eq : (box17503_14_gram2258_run0.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a8)) = box17503_14_gram2258_run8 := by decide +kernel

private def box17503_14_gram2258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2258_run8.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943))).map Grid.toRows)
private def box17503_14_gram2258_run16 : Option (Grid 11) := box17503_14_gram2258_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2258_run16_eq : (box17503_14_gram2258_run8.bind (run row17503Orientation.signs 8 0x504242a04296a2859285954382a0648093a8a285a943)) = box17503_14_gram2258_run16 := by decide +kernel

private def box17503_14_gram2258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2258_run16.bind (run row17503Orientation.signs 3 0x504242a04296))).map Grid.toRows)
private def box17503_14_gram2258_run24 : Option (Grid 11) := box17503_14_gram2258_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2258_run24_eq : (box17503_14_gram2258_run16.bind (run row17503Orientation.signs 3 0x504242a04296)) = box17503_14_gram2258_run24 := by decide +kernel

private theorem box17503_14_gram2258_run : box17503_14_gram2257_left.bind (run row17503Orientation.signs 27 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a851a850a886a787a384a1a381a0818031) = box17503_14_gram2258_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a851a850a886a787a384a1a381a0818031 box17503_14_gram2258_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a8 box17503_14_gram2258_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x504242a04296a2859285954382a0648093a8a285a943 box17503_14_gram2258_run16_eq (box17503_14_gram2258_run24_eq)))

def box17503_14_gram2258 : Tree 11 := .close 27 0x504242a04296a2859285954382a0648093a8a285a943605254a1a98193814381408182a053a851a850a886a787a384a1a381a0818031
private theorem box17503_14_gram2258_checked : box17503_14_gram2258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2257_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2258_run (by decide +kernel)

private def box17503_14_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2257_right.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a850a886a787a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2259_run0 : Option (Grid 11) := box17503_14_gram2259_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2259_run0_eq : (box17503_14_gram2257_right.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a850a886a787a184a1a3819381a0818031)) = box17503_14_gram2259_run0 := by decide +kernel

private def box17503_14_gram2259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2259_run0.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a8))).map Grid.toRows)
private def box17503_14_gram2259_run8 : Option (Grid 11) := box17503_14_gram2259_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2259_run8_eq : (box17503_14_gram2259_run0.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a8)) = box17503_14_gram2259_run8 := by decide +kernel

private def box17503_14_gram2259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2259_run8.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a193814381))).map Grid.toRows)
private def box17503_14_gram2259_run16 : Option (Grid 11) := box17503_14_gram2259_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2259_run16_eq : (box17503_14_gram2259_run8.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a193814381)) = box17503_14_gram2259_run16 := by decide +kernel

private def box17503_14_gram2259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2259_run16.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a06480))).map Grid.toRows)
private def box17503_14_gram2259_run24 : Option (Grid 11) := box17503_14_gram2259_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2259_run24_eq : (box17503_14_gram2259_run16.bind (run row17503Orientation.signs 8 0x9052504295329081324095a893a84296928591a4a94382a06480)) = box17503_14_gram2259_run24 := by decide +kernel

private def box17503_14_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2259_run24.bind (run row17503Orientation.signs 5 0x90525042953290813240))).map Grid.toRows)
private def box17503_14_gram2259_run32 : Option (Grid 11) := box17503_14_gram2259_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2259_run32_eq : (box17503_14_gram2259_run24.bind (run row17503Orientation.signs 5 0x90525042953290813240)) = box17503_14_gram2259_run32 := by decide +kernel

private theorem box17503_14_gram2259_run : box17503_14_gram2257_right.bind (run row17503Orientation.signs 37 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a850a886a787a184a1a3819381a0818031) = box17503_14_gram2259_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a850a886a787a184a1a3819381a0818031 box17503_14_gram2259_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a8 box17503_14_gram2259_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a193814381 box17503_14_gram2259_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504295329081324095a893a84296928591a4a94382a06480 box17503_14_gram2259_run24_eq (box17503_14_gram2259_run32_eq))))

def box17503_14_gram2259 : Tree 11 := .close 37 0x9052504295329081324095a893a84296928591a4a94382a0648095a893a8a9439543605254a1938143814081a25142519031215053a891a851a850a886a787a184a1a3819381a0818031
private theorem box17503_14_gram2259_checked : box17503_14_gram2259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2257_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2259_run (by decide +kernel)

def box17503_14_gram2257 : Tree 11 := .split 4 0x91a454a1a98151a8 1 8 (116816701597386) box17503_14_gram2258 box17503_14_gram2259
private theorem box17503_14_gram2257_checked : box17503_14_gram2257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2256_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2257_run box17503_14_gram2257_left_eq box17503_14_gram2257_right_eq box17503_14_gram2258_checked box17503_14_gram2259_checked

private def box17503_14_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2256_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a4a981a081))).map Grid.toRows)
private def box17503_14_gram2260_run0 : Option (Grid 11) := box17503_14_gram2260_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2260_run0_eq : (box17503_14_gram2256_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a4a981a081)) = box17503_14_gram2260_run0 := by decide +kernel

private def box17503_14_gram2260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2260_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2260_run8 : Option (Grid 11) := box17503_14_gram2260_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2260_run8_eq : (box17503_14_gram2260_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2260_run8 := by decide +kernel

private theorem box17503_14_gram2260_run : box17503_14_gram2256_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a28582a091a4a981a081) = box17503_14_gram2260_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a091a4a981a081 box17503_14_gram2260_run0_eq (box17503_14_gram2260_run8_eq)

private def box17503_14_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2260_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2260_left : Option (Grid 11) := box17503_14_gram2260_leftRows.map Grid.ofRows
private theorem box17503_14_gram2260_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2260_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2260_left := by decide +kernel

private def box17503_14_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2260_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2260_right : Option (Grid 11) := box17503_14_gram2260_rightRows.map Grid.ofRows
private theorem box17503_14_gram2260_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2260_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2260_right := by decide +kernel

private def box17503_14_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2260_left.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2261_run0 : Option (Grid 11) := box17503_14_gram2261_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2261_run0_eq : (box17503_14_gram2260_left.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a891849084908384a140a1a3819381a0818031)) = box17503_14_gram2261_run0 := by decide +kernel

private def box17503_14_gram2261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2261_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a89184))).map Grid.toRows)
private def box17503_14_gram2261_run8 : Option (Grid 11) := box17503_14_gram2261_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2261_run8_eq : (box17503_14_gram2261_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a89184)) = box17503_14_gram2261_run8 := by decide +kernel

private def box17503_14_gram2261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2261_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381))).map Grid.toRows)
private def box17503_14_gram2261_run16 : Option (Grid 11) := box17503_14_gram2261_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2261_run16_eq : (box17503_14_gram2261_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052908192a8a28592859184a9439381)) = box17503_14_gram2261_run16 := by decide +kernel

private def box17503_14_gram2261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2261_run16.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_14_gram2261_run24 : Option (Grid 11) := box17503_14_gram2261_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2261_run24_eq : (box17503_14_gram2261_run16.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_14_gram2261_run24 := by decide +kernel

private theorem box17503_14_gram2261_run : box17503_14_gram2260_left.bind (run row17503Orientation.signs 26 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a891849084908384a140a1a3819381a0818031) = box17503_14_gram2261_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a891849084908384a140a1a3819381a0818031 box17503_14_gram2261_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a89184 box17503_14_gram2261_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a0929052908192a8a28592859184a9439381 box17503_14_gram2261_run16_eq (box17503_14_gram2261_run24_eq)))

def box17503_14_gram2261 : Tree 11 := .close 26 0x90a2a0929052908192a8a28592859184a9439381438184a082a0a9809580431050a891849084908384a140a1a3819381a0818031
private theorem box17503_14_gram2261_checked : box17503_14_gram2261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2260_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2261_run (by decide +kernel)

private def box17503_14_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2260_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a3818031))).map Grid.toRows)
private def box17503_14_gram2262_run0 : Option (Grid 11) := box17503_14_gram2262_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2262_run0_eq : (box17503_14_gram2260_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a3818031)) = box17503_14_gram2262_run0 := by decide +kernel

private def box17503_14_gram2262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2262_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_14_gram2262_run8 : Option (Grid 11) := box17503_14_gram2262_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2262_run8_eq : (box17503_14_gram2262_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a9819381438182a0)) = box17503_14_gram2262_run8 := by decide +kernel

private def box17503_14_gram2262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2262_run8.bind (run row17503Orientation.signs 5 0x84104098905292a8a285))).map Grid.toRows)
private def box17503_14_gram2262_run16 : Option (Grid 11) := box17503_14_gram2262_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2262_run16_eq : (box17503_14_gram2262_run8.bind (run row17503Orientation.signs 5 0x84104098905292a8a285)) = box17503_14_gram2262_run16 := by decide +kernel

private theorem box17503_14_gram2262_run : box17503_14_gram2260_right.bind (run row17503Orientation.signs 21 0x84104098905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a3818031) = box17503_14_gram2262_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84104098905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a3818031 box17503_14_gram2262_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905292a8a2859285a943954354a1a9819381438182a0 box17503_14_gram2262_run8_eq (box17503_14_gram2262_run16_eq))

def box17503_14_gram2262 : Tree 11 := .close 21 0x84104098905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a3818031
private theorem box17503_14_gram2262_checked : box17503_14_gram2262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2260_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2262_run (by decide +kernel)

def box17503_14_gram2260 : Tree 11 := .split 9 0xa28582a0a28582a0a28582a091a4a981a081 1 8 (116816701597386) box17503_14_gram2261 box17503_14_gram2262
private theorem box17503_14_gram2260_checked : box17503_14_gram2260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2256_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2260_run box17503_14_gram2260_left_eq box17503_14_gram2260_right_eq box17503_14_gram2261_checked box17503_14_gram2262_checked

def box17503_14_gram2256 : Tree 11 := .split 4 0x91a451a454a151a4 8 10 (-65054350993799) box17503_14_gram2257 box17503_14_gram2260
private theorem box17503_14_gram2256_checked : box17503_14_gram2256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2255_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2256_run box17503_14_gram2256_left_eq box17503_14_gram2256_right_eq box17503_14_gram2257_checked box17503_14_gram2260_checked

private def box17503_14_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2255_right.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a487a387a184a140a1a271a341a041a031))).map Grid.toRows)
private def box17503_14_gram2263_run0 : Option (Grid 11) := box17503_14_gram2263_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2263_run0_eq : (box17503_14_gram2255_right.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a487a387a184a140a1a271a341a041a031)) = box17503_14_gram2263_run0 := by decide +kernel

private def box17503_14_gram2263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2263_run0.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a4))).map Grid.toRows)
private def box17503_14_gram2263_run8 : Option (Grid 11) := box17503_14_gram2263_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2263_run8_eq : (box17503_14_gram2263_run0.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a4)) = box17503_14_gram2263_run8 := by decide +kernel

private def box17503_14_gram2263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2263_run8.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a371836052))).map Grid.toRows)
private def box17503_14_gram2263_run16 : Option (Grid 11) := box17503_14_gram2263_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2263_run16_eq : (box17503_14_gram2263_run8.bind (run row17503Orientation.signs 8 0x91a4a98132a091a47183a981a37182a0a28591a487a371836052)) = box17503_14_gram2263_run16 := by decide +kernel

private def box17503_14_gram2263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2263_run16.bind (run row17503Orientation.signs 5 0x91a4a98132a091a47183))).map Grid.toRows)
private def box17503_14_gram2263_run24 : Option (Grid 11) := box17503_14_gram2263_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2263_run24_eq : (box17503_14_gram2263_run16.bind (run row17503Orientation.signs 5 0x91a4a98132a091a47183)) = box17503_14_gram2263_run24 := by decide +kernel

private theorem box17503_14_gram2263_run : box17503_14_gram2255_right.bind (run row17503Orientation.signs 29 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a487a387a184a140a1a271a341a041a031) = box17503_14_gram2263_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a487a387a184a140a1a271a341a041a031 box17503_14_gram2263_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a4 box17503_14_gram2263_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x91a4a98132a091a47183a981a37182a0a28591a487a371836052 box17503_14_gram2263_run16_eq (box17503_14_gram2263_run24_eq)))

private def box17503_14_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2263_run24 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2263_left : Option (Grid 11) := box17503_14_gram2263_leftRows.map Grid.ofRows
private theorem box17503_14_gram2263_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2263_run24 0 0 8 10 (-65054350993799) false = box17503_14_gram2263_left := by decide +kernel

private def box17503_14_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2263_run24 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2263_right : Option (Grid 11) := box17503_14_gram2263_rightRows.map Grid.ofRows
private theorem box17503_14_gram2263_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2263_run24 0 0 8 10 (-65054350993799) true = box17503_14_gram2263_right := by decide +kernel

private def box17503_14_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2263_left.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a886a7a28591a4718387a184a1a98184a0))).map Grid.toRows)
private def box17503_14_gram2264_run0 : Option (Grid 11) := box17503_14_gram2264_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2264_run0_eq : (box17503_14_gram2263_left.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a886a7a28591a4718387a184a1a98184a0)) = box17503_14_gram2264_run0 := by decide +kernel

private def box17503_14_gram2264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2264_run0.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a8))).map Grid.toRows)
private def box17503_14_gram2264_run8 : Option (Grid 11) := box17503_14_gram2264_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2264_run8_eq : (box17503_14_gram2264_run0.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a8)) = box17503_14_gram2264_run8 := by decide +kernel

private def box17503_14_gram2264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2264_run8.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a943))).map Grid.toRows)
private def box17503_14_gram2264_run16 : Option (Grid 11) := box17503_14_gram2264_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2264_run16_eq : (box17503_14_gram2264_run8.bind (run row17503Orientation.signs 8 0x10a4a0534052a042504242a053a8429654a392a3a943)) = box17503_14_gram2264_run16 := by decide +kernel

private def box17503_14_gram2264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2264_run16.bind (run row17503Orientation.signs 3 0x10a4a0534052))).map Grid.toRows)
private def box17503_14_gram2264_run24 : Option (Grid 11) := box17503_14_gram2264_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2264_run24_eq : (box17503_14_gram2264_run16.bind (run row17503Orientation.signs 3 0x10a4a0534052)) = box17503_14_gram2264_run24 := by decide +kernel

private theorem box17503_14_gram2264_run : box17503_14_gram2263_left.bind (run row17503Orientation.signs 27 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a886a7a28591a4718387a184a1a98184a0) = box17503_14_gram2264_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a886a7a28591a4718387a184a1a98184a0 box17503_14_gram2264_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a8 box17503_14_gram2264_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x10a4a0534052a042504242a053a8429654a392a3a943 box17503_14_gram2264_run16_eq (box17503_14_gram2264_run24_eq)))

def box17503_14_gram2264 : Tree 11 := .close 27 0x10a4a0534052a042504242a053a8429654a392a3a94343a193814381a371648053a891a850a886a7a28591a4718387a184a1a98184a0
private theorem box17503_14_gram2264_checked : box17503_14_gram2264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2263_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2264_run (by decide +kernel)

private def box17503_14_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2263_right.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7a28591a487a3a9819781438184a082a0))).map Grid.toRows)
private def box17503_14_gram2265_run0 : Option (Grid 11) := box17503_14_gram2265_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run0_eq : (box17503_14_gram2263_right.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7a28591a487a3a9819781438184a082a0)) = box17503_14_gram2265_run0 := by decide +kernel

private def box17503_14_gram2265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7))).map Grid.toRows)
private def box17503_14_gram2265_run8 : Option (Grid 11) := box17503_14_gram2265_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run8_eq : (box17503_14_gram2265_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7)) = box17503_14_gram2265_run8 := by decide +kernel

private def box17503_14_gram2265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781))).map Grid.toRows)
private def box17503_14_gram2265_run16 : Option (Grid 11) := box17503_14_gram2265_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run16_eq : (box17503_14_gram2265_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781)) = box17503_14_gram2265_run16 := by decide +kernel

private def box17503_14_gram2265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run16.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a37192716480))).map Grid.toRows)
private def box17503_14_gram2265_run24 : Option (Grid 11) := box17503_14_gram2265_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run24_eq : (box17503_14_gram2265_run16.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a37192716480)) = box17503_14_gram2265_run24 := by decide +kernel

private def box17503_14_gram2265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run24.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a4))).map Grid.toRows)
private def box17503_14_gram2265_run32 : Option (Grid 11) := box17503_14_gram2265_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run32_eq : (box17503_14_gram2265_run24.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a4)) = box17503_14_gram2265_run32 := by decide +kernel

private def box17503_14_gram2265_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run32.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a2539271))).map Grid.toRows)
private def box17503_14_gram2265_run40 : Option (Grid 11) := box17503_14_gram2265_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run40_eq : (box17503_14_gram2265_run32.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a2539271)) = box17503_14_gram2265_run40 := by decide +kernel

private def box17503_14_gram2265_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run40.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a240))).map Grid.toRows)
private def box17503_14_gram2265_run48 : Option (Grid 11) := box17503_14_gram2265_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run48_eq : (box17503_14_gram2265_run40.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a240)) = box17503_14_gram2265_run48 := by decide +kernel

private def box17503_14_gram2265_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run48.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a4))).map Grid.toRows)
private def box17503_14_gram2265_run56 : Option (Grid 11) := box17503_14_gram2265_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run56_eq : (box17503_14_gram2265_run48.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a4)) = box17503_14_gram2265_run56 := by decide +kernel

private def box17503_14_gram2265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run56.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042))).map Grid.toRows)
private def box17503_14_gram2265_run64 : Option (Grid 11) := box17503_14_gram2265_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run64_eq : (box17503_14_gram2265_run56.bind (run row17503Orientation.signs 8 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042)) = box17503_14_gram2265_run64 := by decide +kernel

private def box17503_14_gram2265_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2265_run64.bind (run row17503Orientation.signs 7 0x312032a882a5a28521a482a3a253))).map Grid.toRows)
private def box17503_14_gram2265_run72 : Option (Grid 11) := box17503_14_gram2265_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2265_run72_eq : (box17503_14_gram2265_run64.bind (run row17503Orientation.signs 7 0x312032a882a5a28521a482a3a253)) = box17503_14_gram2265_run72 := by decide +kernel

private theorem box17503_14_gram2265_run : box17503_14_gram2263_right.bind (run row17503Orientation.signs 79 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7a28591a487a3a9819781438184a082a0) = box17503_14_gram2265_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7a28591a487a3a9819781438184a082a0 box17503_14_gram2265_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7 box17503_14_gram2265_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781 box17503_14_gram2265_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a37192716480 box17503_14_gram2265_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a4 box17503_14_gram2265_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a2539271 box17503_14_gram2265_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a240 box17503_14_gram2265_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a4 box17503_14_gram2265_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042 box17503_14_gram2265_run64_eq (box17503_14_gram2265_run72_eq)))))))))

def box17503_14_gram2265 : Tree 11 := .close 79 0x312032a882a5a28521a482a3a25342a0a24032104296a28521a482a3a042927142a021a0a24032404296a28591a482a372a3a9819781a371927121a0a24032404296a28582a372a37183a253927121a06480324053a886a74296a28591a487a382a372a3a9819781a3719271648032404296728591a471836052a9819781927142a021a0648075a872a850a886a7a28591a487a3a9819781438184a082a0
private theorem box17503_14_gram2265_checked : box17503_14_gram2265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2263_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2265_run (by decide +kernel)

def box17503_14_gram2263 : Tree 11 := .split 29 0x91a4a98132a091a47183a981a37182a0a28591a487a37183605254a1a98182a0a310431050a891a451a487a387a184a140a1a271a341a041a031 8 10 (-65054350993799) box17503_14_gram2264 box17503_14_gram2265
private theorem box17503_14_gram2263_checked : box17503_14_gram2263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2255_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2263_run box17503_14_gram2263_left_eq box17503_14_gram2263_right_eq box17503_14_gram2264_checked box17503_14_gram2265_checked

def box17503_14_gram2255 : Tree 11 := .split 1 0x8031 1 10 (188337404563329) box17503_14_gram2256 box17503_14_gram2263
private theorem box17503_14_gram2255_checked : box17503_14_gram2255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2254_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2255_run box17503_14_gram2255_left_eq box17503_14_gram2255_right_eq box17503_14_gram2256_checked box17503_14_gram2263_checked

private def box17503_14_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2254_right.bind (run row17503Orientation.signs 8 0x718387a354a1a37151a851a4718387a1))).map Grid.toRows)
private def box17503_14_gram2266_run0 : Option (Grid 11) := box17503_14_gram2266_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2266_run0_eq : (box17503_14_gram2254_right.bind (run row17503Orientation.signs 8 0x718387a354a1a37151a851a4718387a1)) = box17503_14_gram2266_run0 := by decide +kernel

private theorem box17503_14_gram2266_run : box17503_14_gram2254_right.bind (run row17503Orientation.signs 8 0x718387a354a1a37151a851a4718387a1) = box17503_14_gram2266_run0 :=
  box17503_14_gram2266_run0_eq

private def box17503_14_gram2266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2266_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2266_left : Option (Grid 11) := box17503_14_gram2266_leftRows.map Grid.ofRows
private theorem box17503_14_gram2266_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2266_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2266_left := by decide +kernel

private def box17503_14_gram2266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2266_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2266_right : Option (Grid 11) := box17503_14_gram2266_rightRows.map Grid.ofRows
private theorem box17503_14_gram2266_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2266_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2266_right := by decide +kernel

private def box17503_14_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2266_left.bind (run row17503Orientation.signs 8 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a891a851a891a4a183718387a184a19381))).map Grid.toRows)
private def box17503_14_gram2267_run0 : Option (Grid 11) := box17503_14_gram2267_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2267_run0_eq : (box17503_14_gram2266_left.bind (run row17503Orientation.signs 8 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a891a851a891a4a183718387a184a19381)) = box17503_14_gram2267_run0 := by decide +kernel

private def box17503_14_gram2267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2267_run0.bind (run row17503Orientation.signs 8 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a8))).map Grid.toRows)
private def box17503_14_gram2267_run8 : Option (Grid 11) := box17503_14_gram2267_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2267_run8_eq : (box17503_14_gram2267_run0.bind (run row17503Orientation.signs 8 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a8)) = box17503_14_gram2267_run8 := by decide +kernel

private def box17503_14_gram2267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2267_run8.bind (run row17503Orientation.signs 6 0x95a3a9439381438153a891a4))).map Grid.toRows)
private def box17503_14_gram2267_run16 : Option (Grid 11) := box17503_14_gram2267_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2267_run16_eq : (box17503_14_gram2267_run8.bind (run row17503Orientation.signs 6 0x95a3a9439381438153a891a4)) = box17503_14_gram2267_run16 := by decide +kernel

private theorem box17503_14_gram2267_run : box17503_14_gram2266_left.bind (run row17503Orientation.signs 22 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a891a851a891a4a183718387a184a19381) = box17503_14_gram2267_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a891a851a891a4a183718387a184a19381 box17503_14_gram2267_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a8 box17503_14_gram2267_run8_eq (box17503_14_gram2267_run16_eq))

private def box17503_14_gram2267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2267_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2267_left : Option (Grid 11) := box17503_14_gram2267_leftRows.map Grid.ofRows
private theorem box17503_14_gram2267_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2267_run16 0 0 1 8 (140773561118213) false = box17503_14_gram2267_left := by decide +kernel

private def box17503_14_gram2267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2267_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2267_right : Option (Grid 11) := box17503_14_gram2267_rightRows.map Grid.ofRows
private theorem box17503_14_gram2267_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2267_run16 0 0 1 8 (140773561118213) true = box17503_14_gram2267_right := by decide +kernel

private def box17503_14_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2267_left.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3a1837183a94384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2268_run0 : Option (Grid 11) := box17503_14_gram2268_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run0_eq : (box17503_14_gram2267_left.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3a1837183a94384a193814381a0818031)) = box17503_14_gram2268_run0 := by decide +kernel

private def box17503_14_gram2268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run0.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3))).map Grid.toRows)
private def box17503_14_gram2268_run8 : Option (Grid 11) := box17503_14_gram2268_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run8_eq : (box17503_14_gram2268_run0.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3)) = box17503_14_gram2268_run8 := by decide +kernel

private def box17503_14_gram2268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run8.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a2712150))).map Grid.toRows)
private def box17503_14_gram2268_run16 : Option (Grid 11) := box17503_14_gram2268_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run16_eq : (box17503_14_gram2268_run8.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a2712150)) = box17503_14_gram2268_run16 := by decide +kernel

private def box17503_14_gram2268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run16.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a9436052))).map Grid.toRows)
private def box17503_14_gram2268_run24 : Option (Grid 11) := box17503_14_gram2268_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run24_eq : (box17503_14_gram2268_run16.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a9436052)) = box17503_14_gram2268_run24 := by decide +kernel

private def box17503_14_gram2268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run24.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a8))).map Grid.toRows)
private def box17503_14_gram2268_run32 : Option (Grid 11) := box17503_14_gram2268_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run32_eq : (box17503_14_gram2268_run24.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a8)) = box17503_14_gram2268_run32 := by decide +kernel

private def box17503_14_gram2268_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run32.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a9434081))).map Grid.toRows)
private def box17503_14_gram2268_run40 : Option (Grid 11) := box17503_14_gram2268_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run40_eq : (box17503_14_gram2268_run32.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a9434081)) = box17503_14_gram2268_run40 := by decide +kernel

private def box17503_14_gram2268_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run40.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a943905250426480))).map Grid.toRows)
private def box17503_14_gram2268_run48 : Option (Grid 11) := box17503_14_gram2268_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run48_eq : (box17503_14_gram2268_run40.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a943905250426480)) = box17503_14_gram2268_run48 := by decide +kernel

private def box17503_14_gram2268_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run48.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4))).map Grid.toRows)
private def box17503_14_gram2268_run56 : Option (Grid 11) := box17503_14_gram2268_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run56_eq : (box17503_14_gram2268_run48.bind (run row17503Orientation.signs 8 0x905250429081927172619180213032a993a872964296a28591a4)) = box17503_14_gram2268_run56 := by decide +kernel

private def box17503_14_gram2268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2268_run56.bind (run row17503Orientation.signs 5 0x90525042908192717261))).map Grid.toRows)
private def box17503_14_gram2268_run64 : Option (Grid 11) := box17503_14_gram2268_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2268_run64_eq : (box17503_14_gram2268_run56.bind (run row17503Orientation.signs 5 0x90525042908192717261)) = box17503_14_gram2268_run64 := by decide +kernel

private theorem box17503_14_gram2268_run : box17503_14_gram2267_left.bind (run row17503Orientation.signs 69 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3a1837183a94384a193814381a0818031) = box17503_14_gram2268_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3a1837183a94384a193814381a0818031 box17503_14_gram2268_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3 box17503_14_gram2268_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a2712150 box17503_14_gram2268_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a9436052 box17503_14_gram2268_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a8 box17503_14_gram2268_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a9434081 box17503_14_gram2268_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a943905250426480 box17503_14_gram2268_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x905250429081927172619180213032a993a872964296a28591a4 box17503_14_gram2268_run56_eq (box17503_14_gram2268_run64_eq))))))))

def box17503_14_gram2268 : Tree 11 := .close 69 0x905250429081927172619180213032a993a872964296a28591a4619492a382a3a253a9439052504264803240612095a893a84296a285a943408192717251425182a06480215075a893a853a886a791a451a484a354a3a943605284a19781438190814081a371a271215093a890a850a8519891a451a484a354a3a1837183a94384a193814381a0818031
private theorem box17503_14_gram2268_checked : box17503_14_gram2268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2267_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2268_run (by decide +kernel)

private def box17503_14_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2267_right.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183a94387a184a140a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2269_run0 : Option (Grid 11) := box17503_14_gram2269_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run0_eq : (box17503_14_gram2267_right.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183a94387a184a140a193814381a0818031)) = box17503_14_gram2269_run0 := by decide +kernel

private def box17503_14_gram2269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run0.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183))).map Grid.toRows)
private def box17503_14_gram2269_run8 : Option (Grid 11) := box17503_14_gram2269_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run8_eq : (box17503_14_gram2269_run0.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183)) = box17503_14_gram2269_run8 := by decide +kernel

private def box17503_14_gram2269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run8.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a8))).map Grid.toRows)
private def box17503_14_gram2269_run16 : Option (Grid 11) := box17503_14_gram2269_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run16_eq : (box17503_14_gram2269_run8.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a8)) = box17503_14_gram2269_run16 := by decide +kernel

private def box17503_14_gram2269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run16.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480))).map Grid.toRows)
private def box17503_14_gram2269_run24 : Option (Grid 11) := box17503_14_gram2269_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run24_eq : (box17503_14_gram2269_run16.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480)) = box17503_14_gram2269_run24 := by decide +kernel

private def box17503_14_gram2269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run24.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a19781))).map Grid.toRows)
private def box17503_14_gram2269_run32 : Option (Grid 11) := box17503_14_gram2269_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run32_eq : (box17503_14_gram2269_run24.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a19781)) = box17503_14_gram2269_run32 := by decide +kernel

private def box17503_14_gram2269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run32.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198))).map Grid.toRows)
private def box17503_14_gram2269_run40 : Option (Grid 11) := box17503_14_gram2269_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run40_eq : (box17503_14_gram2269_run32.bind (run row17503Orientation.signs 8 0x905250429532927172612150324095a893a853a850a85198)) = box17503_14_gram2269_run40 := by decide +kernel

private def box17503_14_gram2269_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2269_run40.bind (run row17503Orientation.signs 4 0x9052504295329271))).map Grid.toRows)
private def box17503_14_gram2269_run48 : Option (Grid 11) := box17503_14_gram2269_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2269_run48_eq : (box17503_14_gram2269_run40.bind (run row17503Orientation.signs 4 0x9052504295329271)) = box17503_14_gram2269_run48 := by decide +kernel

private theorem box17503_14_gram2269_run : box17503_14_gram2267_right.bind (run row17503Orientation.signs 52 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183a94387a184a140a193814381a0818031) = box17503_14_gram2269_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183a94387a184a140a193814381a0818031 box17503_14_gram2269_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183 box17503_14_gram2269_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a8 box17503_14_gram2269_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480 box17503_14_gram2269_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a19781 box17503_14_gram2269_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x905250429532927172612150324095a893a853a850a85198 box17503_14_gram2269_run40_eq (box17503_14_gram2269_run48_eq))))))

def box17503_14_gram2269 : Tree 11 := .close 52 0x905250429532927172612150324095a893a853a850a85198429691a451a4619454a3a94340a1978143819081a371927172514251a0316480215097a875a893a891a861a851a890a850a886a791a451a484a354a3a1837183a94387a184a140a193814381a0818031
private theorem box17503_14_gram2269_checked : box17503_14_gram2269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2267_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2269_run (by decide +kernel)

def box17503_14_gram2267 : Tree 11 := .split 22 0x95a3a9439381438153a891a484a34381a371a941a0319031503153a891a851a891a4a183718387a184a19381 1 8 (140773561118213) box17503_14_gram2268 box17503_14_gram2269
private theorem box17503_14_gram2267_checked : box17503_14_gram2267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2266_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2267_run box17503_14_gram2267_left_eq box17503_14_gram2267_right_eq box17503_14_gram2268_checked box17503_14_gram2269_checked

private def box17503_14_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2266_right.bind (run row17503Orientation.signs 8 0x938191a454a34381a94153a891a487a391a8))).map Grid.toRows)
private def box17503_14_gram2270_run0 : Option (Grid 11) := box17503_14_gram2270_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2270_run0_eq : (box17503_14_gram2266_right.bind (run row17503Orientation.signs 8 0x938191a454a34381a94153a891a487a391a8)) = box17503_14_gram2270_run0 := by decide +kernel

private def box17503_14_gram2270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2270_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_14_gram2270_run8 : Option (Grid 11) := box17503_14_gram2270_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2270_run8_eq : (box17503_14_gram2270_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_14_gram2270_run8 := by decide +kernel

private theorem box17503_14_gram2270_run : box17503_14_gram2266_right.bind (run row17503Orientation.signs 9 0x938191a454a34381a94153a891a487a391a8) = box17503_14_gram2270_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938191a454a34381a94153a891a487a391a8 box17503_14_gram2270_run0_eq (box17503_14_gram2270_run8_eq)

private def box17503_14_gram2270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2270_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2270_left : Option (Grid 11) := box17503_14_gram2270_leftRows.map Grid.ofRows
private theorem box17503_14_gram2270_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2270_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2270_left := by decide +kernel

private def box17503_14_gram2270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2270_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2270_right : Option (Grid 11) := box17503_14_gram2270_rightRows.map Grid.ofRows
private theorem box17503_14_gram2270_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2270_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2270_right := by decide +kernel

private def box17503_14_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2270_left.bind (run row17503Orientation.signs 8 0x978195a3a943438193a891a4a94384a14381a371a18384a1a981938190318031))).map Grid.toRows)
private def box17503_14_gram2271_run0 : Option (Grid 11) := box17503_14_gram2271_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2271_run0_eq : (box17503_14_gram2270_left.bind (run row17503Orientation.signs 8 0x978195a3a943438193a891a4a94384a14381a371a18384a1a981938190318031)) = box17503_14_gram2271_run0 := by decide +kernel

private def box17503_14_gram2271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2271_run0.bind (run row17503Orientation.signs 8 0x978195a3a943438193a891a4a94384a1))).map Grid.toRows)
private def box17503_14_gram2271_run8 : Option (Grid 11) := box17503_14_gram2271_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2271_run8_eq : (box17503_14_gram2271_run0.bind (run row17503Orientation.signs 8 0x978195a3a943438193a891a4a94384a1)) = box17503_14_gram2271_run8 := by decide +kernel

private theorem box17503_14_gram2271_run : box17503_14_gram2270_left.bind (run row17503Orientation.signs 16 0x978195a3a943438193a891a4a94384a14381a371a18384a1a981938190318031) = box17503_14_gram2271_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x978195a3a943438193a891a4a94384a14381a371a18384a1a981938190318031 box17503_14_gram2271_run0_eq (box17503_14_gram2271_run8_eq)

private def box17503_14_gram2271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2271_run8 0 0 1 10 (187599941265682) false).map Grid.toRows)
private def box17503_14_gram2271_left : Option (Grid 11) := box17503_14_gram2271_leftRows.map Grid.ofRows
private theorem box17503_14_gram2271_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2271_run8 0 0 1 10 (187599941265682) false = box17503_14_gram2271_left := by decide +kernel

private def box17503_14_gram2271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2271_run8 0 0 1 10 (187599941265682) true).map Grid.toRows)
private def box17503_14_gram2271_right : Option (Grid 11) := box17503_14_gram2271_rightRows.map Grid.ofRows
private theorem box17503_14_gram2271_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2271_run8 0 0 1 10 (187599941265682) true = box17503_14_gram2271_right := by decide +kernel

private def box17503_14_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2271_left.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a851a850a891a4a94384a1a081a371a271))).map Grid.toRows)
private def box17503_14_gram2272_run0 : Option (Grid 11) := box17503_14_gram2272_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run0_eq : (box17503_14_gram2271_left.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a851a850a891a4a94384a1a081a371a271)) = box17503_14_gram2272_run0 := by decide +kernel

private def box17503_14_gram2272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run0.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a8))).map Grid.toRows)
private def box17503_14_gram2272_run8 : Option (Grid 11) := box17503_14_gram2272_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run8_eq : (box17503_14_gram2272_run0.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a8)) = box17503_14_gram2272_run8 := by decide +kernel

private def box17503_14_gram2272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run8.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943))).map Grid.toRows)
private def box17503_14_gram2272_run16 : Option (Grid 11) := box17503_14_gram2272_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run16_eq : (box17503_14_gram2272_run8.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943)) = box17503_14_gram2272_run16 := by decide +kernel

private def box17503_14_gram2272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run16.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943))).map Grid.toRows)
private def box17503_14_gram2272_run24 : Option (Grid 11) := box17503_14_gram2272_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run24_eq : (box17503_14_gram2272_run16.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943)) = box17503_14_gram2272_run24 := by decide +kernel

private def box17503_14_gram2272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run24.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180))).map Grid.toRows)
private def box17503_14_gram2272_run32 : Option (Grid 11) := box17503_14_gram2272_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run32_eq : (box17503_14_gram2272_run24.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180)) = box17503_14_gram2272_run32 := by decide +kernel

private def box17503_14_gram2272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run32.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a94298))).map Grid.toRows)
private def box17503_14_gram2272_run40 : Option (Grid 11) := box17503_14_gram2272_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run40_eq : (box17503_14_gram2272_run32.bind (run row17503Orientation.signs 8 0x205454a342935043509242a14381908140818490321032a94298)) = box17503_14_gram2272_run40 := by decide +kernel

private def box17503_14_gram2272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2272_run40.bind (run row17503Orientation.signs 5 0x205454a3429350435092))).map Grid.toRows)
private def box17503_14_gram2272_run48 : Option (Grid 11) := box17503_14_gram2272_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2272_run48_eq : (box17503_14_gram2272_run40.bind (run row17503Orientation.signs 5 0x205454a3429350435092)) = box17503_14_gram2272_run48 := by decide +kernel

private theorem box17503_14_gram2272_run : box17503_14_gram2271_left.bind (run row17503Orientation.signs 53 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a851a850a891a4a94384a1a081a371a271) = box17503_14_gram2272_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a851a850a891a4a94384a1a081a371a271 box17503_14_gram2272_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a8 box17503_14_gram2272_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943 box17503_14_gram2272_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943 box17503_14_gram2272_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180 box17503_14_gram2272_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x205454a342935043509242a14381908140818490321032a94298 box17503_14_gram2272_run40_eq (box17503_14_gram2272_run48_eq))))))

def box17503_14_gram2272 : Tree 11 := .close 53 0x205454a342935043509242a14381908140818490321032a9429821988295a28592859052425182a09180213032a995a893a8a285928591a4a943905282a0321095a893a890a8a285a943438140819271725182a0215075a893a851a850a891a4a94384a1a081a371a271
private theorem box17503_14_gram2272_checked : box17503_14_gram2272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2271_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2272_run (by decide +kernel)

private def box17503_14_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2271_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a495a3a9434381a37184a082a0718387a184a140a1a081a271a031))).map Grid.toRows)
private def box17503_14_gram2273_run0 : Option (Grid 11) := box17503_14_gram2273_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2273_run0_eq : (box17503_14_gram2271_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a495a3a9434381a37184a082a0718387a184a140a1a081a271a031)) = box17503_14_gram2273_run0 := by decide +kernel

private def box17503_14_gram2273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2273_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a495a3a9434381a37184a0))).map Grid.toRows)
private def box17503_14_gram2273_run8 : Option (Grid 11) := box17503_14_gram2273_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2273_run8_eq : (box17503_14_gram2273_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a495a3a9434381a37184a0)) = box17503_14_gram2273_run8 := by decide +kernel

private def box17503_14_gram2273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2273_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298))).map Grid.toRows)
private def box17503_14_gram2273_run16 : Option (Grid 11) := box17503_14_gram2273_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2273_run16_eq : (box17503_14_gram2273_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298)) = box17503_14_gram2273_run16 := by decide +kernel

private theorem box17503_14_gram2273_run : box17503_14_gram2271_right.bind (run row17503Orientation.signs 21 0x321032a921a993a8a298a285928591a495a3a9434381a37184a082a0718387a184a140a1a081a271a031) = box17503_14_gram2273_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a8a298a285928591a495a3a9434381a37184a082a0718387a184a140a1a081a271a031 box17503_14_gram2273_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a8a298a285928591a495a3a9434381a37184a0 box17503_14_gram2273_run8_eq (box17503_14_gram2273_run16_eq))

def box17503_14_gram2273 : Tree 11 := .close 21 0x321032a921a993a8a298a285928591a495a3a9434381a37184a082a0718387a184a140a1a081a271a031
private theorem box17503_14_gram2273_checked : box17503_14_gram2273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2271_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2273_run (by decide +kernel)

def box17503_14_gram2271 : Tree 11 := .split 16 0x978195a3a943438193a891a4a94384a14381a371a18384a1a981938190318031 1 10 (187599941265682) box17503_14_gram2272 box17503_14_gram2273
private theorem box17503_14_gram2271_checked : box17503_14_gram2271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2270_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2271_run box17503_14_gram2271_left_eq box17503_14_gram2271_right_eq box17503_14_gram2272_checked box17503_14_gram2273_checked

private def box17503_14_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2270_right.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a943504387a184a140a1a98193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2274_run0 : Option (Grid 11) := box17503_14_gram2274_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run0_eq : (box17503_14_gram2270_right.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a943504387a184a140a1a98193814381a0818031)) = box17503_14_gram2274_run0 := by decide +kernel

private def box17503_14_gram2274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a9435043))).map Grid.toRows)
private def box17503_14_gram2274_run8 : Option (Grid 11) := box17503_14_gram2274_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run8_eq : (box17503_14_gram2274_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a9435043)) = box17503_14_gram2274_run8 := by decide +kernel

private def box17503_14_gram2274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a8))).map Grid.toRows)
private def box17503_14_gram2274_run16 : Option (Grid 11) := box17503_14_gram2274_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run16_eq : (box17503_14_gram2274_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a8)) = box17503_14_gram2274_run16 := by decide +kernel

private def box17503_14_gram2274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a9436052))).map Grid.toRows)
private def box17503_14_gram2274_run24 : Option (Grid 11) := box17503_14_gram2274_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run24_eq : (box17503_14_gram2274_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a9436052)) = box17503_14_gram2274_run24 := by decide +kernel

private def box17503_14_gram2274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a7))).map Grid.toRows)
private def box17503_14_gram2274_run32 : Option (Grid 11) := box17503_14_gram2274_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run32_eq : (box17503_14_gram2274_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a7)) = box17503_14_gram2274_run32 := by decide +kernel

private def box17503_14_gram2274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a27192717251))).map Grid.toRows)
private def box17503_14_gram2274_run40 : Option (Grid 11) := box17503_14_gram2274_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run40_eq : (box17503_14_gram2274_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a27192717251)) = box17503_14_gram2274_run40 := by decide +kernel

private def box17503_14_gram2274_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run40.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a8))).map Grid.toRows)
private def box17503_14_gram2274_run48 : Option (Grid 11) := box17503_14_gram2274_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run48_eq : (box17503_14_gram2274_run40.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293a25390525042324095a8)) = box17503_14_gram2274_run48 := by decide +kernel

private def box17503_14_gram2274_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2274_run48.bind (run row17503Orientation.signs 3 0x20a8a09882a5))).map Grid.toRows)
private def box17503_14_gram2274_run56 : Option (Grid 11) := box17503_14_gram2274_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2274_run56_eq : (box17503_14_gram2274_run48.bind (run row17503Orientation.signs 3 0x20a8a09882a5)) = box17503_14_gram2274_run56 := by decide +kernel

private theorem box17503_14_gram2274_run : box17503_14_gram2270_right.bind (run row17503Orientation.signs 59 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a943504387a184a140a1a98193814381a0818031) = box17503_14_gram2274_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a943504387a184a140a1a98193814381a0818031 box17503_14_gram2274_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a9435043 box17503_14_gram2274_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a8 box17503_14_gram2274_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a9436052 box17503_14_gram2274_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a7 box17503_14_gram2274_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a27192717251 box17503_14_gram2274_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x20a8a09882a5a28582a3a293a25390525042324095a8 box17503_14_gram2274_run48_eq (box17503_14_gram2274_run56_eq)))))))

def box17503_14_gram2274 : Tree 11 := .close 59 0x20a8a09882a5a28582a3a293a25390525042324095a893a8429654a3a9434381a2719271725142516480215075a893a853a850a886a791a451a487a395a384a354a3a943605284a140a197814381a371a031903193a851a850a884a3a1837183a083a943504387a184a140a1a98193814381a0818031
private theorem box17503_14_gram2274_checked : box17503_14_gram2274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2270_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2274_run (by decide +kernel)

def box17503_14_gram2270 : Tree 11 := .split 9 0x938191a454a34381a94153a891a487a391a8 1 8 (140773561118213) box17503_14_gram2271 box17503_14_gram2274
private theorem box17503_14_gram2270_checked : box17503_14_gram2270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2266_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2270_run box17503_14_gram2270_left_eq box17503_14_gram2270_right_eq box17503_14_gram2271_checked box17503_14_gram2274_checked

def box17503_14_gram2266 : Tree 11 := .split 8 0x718387a354a1a37151a851a4718387a1 8 10 (-65054350993799) box17503_14_gram2267 box17503_14_gram2270
private theorem box17503_14_gram2266_checked : box17503_14_gram2266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2254_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2266_run box17503_14_gram2266_left_eq box17503_14_gram2266_right_eq box17503_14_gram2267_checked box17503_14_gram2270_checked

def box17503_14_gram2254 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram2255 box17503_14_gram2266
theorem box17503_14_gram2254_checked : box17503_14_gram2254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2240_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2254_run box17503_14_gram2254_left_eq box17503_14_gram2254_right_eq box17503_14_gram2255_checked box17503_14_gram2266_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

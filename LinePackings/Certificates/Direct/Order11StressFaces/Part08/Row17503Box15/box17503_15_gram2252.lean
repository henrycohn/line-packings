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
private def box17503_15_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2220_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371))).map Grid.toRows)
private def box17503_15_gram2252_run0 : Option (Grid 11) := box17503_15_gram2252_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2252_run0_eq : (box17503_15_gram2220_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371)) = box17503_15_gram2252_run0 := by decide +kernel

private theorem box17503_15_gram2252_run : box17503_15_gram2220_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371) = box17503_15_gram2252_run0 :=
  box17503_15_gram2252_run0_eq

private def box17503_15_gram2252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2252_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2252_left : Option (Grid 11) := box17503_15_gram2252_leftRows.map Grid.ofRows
private theorem box17503_15_gram2252_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2252_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2252_left := by decide +kernel

private def box17503_15_gram2252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2252_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2252_right : Option (Grid 11) := box17503_15_gram2252_rightRows.map Grid.ofRows
private theorem box17503_15_gram2252_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2252_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2252_right := by decide +kernel

private def box17503_15_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2252_left.bind (run row17503Orientation.signs 2 0x9031a941))).map Grid.toRows)
private def box17503_15_gram2253_run0 : Option (Grid 11) := box17503_15_gram2253_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2253_run0_eq : (box17503_15_gram2252_left.bind (run row17503Orientation.signs 2 0x9031a941)) = box17503_15_gram2253_run0 := by decide +kernel

private theorem box17503_15_gram2253_run : box17503_15_gram2252_left.bind (run row17503Orientation.signs 2 0x9031a941) = box17503_15_gram2253_run0 :=
  box17503_15_gram2253_run0_eq

private def box17503_15_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2253_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2253_left : Option (Grid 11) := box17503_15_gram2253_leftRows.map Grid.ofRows
private theorem box17503_15_gram2253_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2253_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2253_left := by decide +kernel

private def box17503_15_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2253_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2253_right : Option (Grid 11) := box17503_15_gram2253_rightRows.map Grid.ofRows
private theorem box17503_15_gram2253_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2253_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2253_right := by decide +kernel

private def box17503_15_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2253_left.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram2254_run0 : Option (Grid 11) := box17503_15_gram2254_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2254_run0_eq : (box17503_15_gram2253_left.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a884a1a3818031)) = box17503_15_gram2254_run0 := by decide +kernel

private def box17503_15_gram2254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2254_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_15_gram2254_run8 : Option (Grid 11) := box17503_15_gram2254_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2254_run8_eq : (box17503_15_gram2254_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_15_gram2254_run8 := by decide +kernel

private theorem box17503_15_gram2254_run : box17503_15_gram2253_left.bind (run row17503Orientation.signs 9 0x954354a1438193a853a851a884a1a3818031) = box17503_15_gram2254_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1438193a853a851a884a1a3818031 box17503_15_gram2254_run0_eq (box17503_15_gram2254_run8_eq)

private def box17503_15_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2254_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2254_left : Option (Grid 11) := box17503_15_gram2254_leftRows.map Grid.ofRows
private theorem box17503_15_gram2254_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2254_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2254_left := by decide +kernel

private def box17503_15_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2254_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2254_right : Option (Grid 11) := box17503_15_gram2254_rightRows.map Grid.ofRows
private theorem box17503_15_gram2254_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2254_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2254_right := by decide +kernel

private def box17503_15_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2254_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381))).map Grid.toRows)
private def box17503_15_gram2255_run0 : Option (Grid 11) := box17503_15_gram2255_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2255_run0_eq : (box17503_15_gram2254_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381)) = box17503_15_gram2255_run0 := by decide +kernel

private theorem box17503_15_gram2255_run : box17503_15_gram2254_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381) = box17503_15_gram2255_run0 :=
  box17503_15_gram2255_run0_eq

private def box17503_15_gram2255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2255_run0 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2255_left : Option (Grid 11) := box17503_15_gram2255_leftRows.map Grid.ofRows
private theorem box17503_15_gram2255_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2255_run0 0 0 8 10 (-47612569446528) false = box17503_15_gram2255_left := by decide +kernel

private def box17503_15_gram2255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2255_run0 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2255_right : Option (Grid 11) := box17503_15_gram2255_rightRows.map Grid.ofRows
private theorem box17503_15_gram2255_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2255_run0 0 0 8 10 (-47612569446528) true = box17503_15_gram2255_right := by decide +kernel

private def box17503_15_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2255_left.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2256_run0 : Option (Grid 11) := box17503_15_gram2256_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run0_eq : (box17503_15_gram2255_left.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2256_run0 := by decide +kernel

private def box17503_15_gram2256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram2256_run8 : Option (Grid 11) := box17503_15_gram2256_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run8_eq : (box17503_15_gram2256_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a8)) = box17503_15_gram2256_run8 := by decide +kernel

private def box17503_15_gram2256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a1))).map Grid.toRows)
private def box17503_15_gram2256_run16 : Option (Grid 11) := box17503_15_gram2256_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run16_eq : (box17503_15_gram2256_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a1)) = box17503_15_gram2256_run16 := by decide +kernel

private def box17503_15_gram2256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a8))).map Grid.toRows)
private def box17503_15_gram2256_run24 : Option (Grid 11) := box17503_15_gram2256_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run24_eq : (box17503_15_gram2256_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a8)) = box17503_15_gram2256_run24 := by decide +kernel

private def box17503_15_gram2256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184))).map Grid.toRows)
private def box17503_15_gram2256_run32 : Option (Grid 11) := box17503_15_gram2256_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run32_eq : (box17503_15_gram2256_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184)) = box17503_15_gram2256_run32 := by decide +kernel

private def box17503_15_gram2256_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980))).map Grid.toRows)
private def box17503_15_gram2256_run40 : Option (Grid 11) := box17503_15_gram2256_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run40_eq : (box17503_15_gram2256_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a1a2514251a04121a0a980)) = box17503_15_gram2256_run40 := by decide +kernel

private def box17503_15_gram2256_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2256_run40.bind (run row17503Orientation.signs 4 0x2054429350435092))).map Grid.toRows)
private def box17503_15_gram2256_run48 : Option (Grid 11) := box17503_15_gram2256_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2256_run48_eq : (box17503_15_gram2256_run40.bind (run row17503Orientation.signs 4 0x2054429350435092)) = box17503_15_gram2256_run48 := by decide +kernel

private theorem box17503_15_gram2256_run : box17503_15_gram2255_left.bind (run row17503Orientation.signs 52 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram2256_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_15_gram2256_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a8 box17503_15_gram2256_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a1 box17503_15_gram2256_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a8 box17503_15_gram2256_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184 box17503_15_gram2256_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935043509292a190a150a1a2514251a04121a0a980 box17503_15_gram2256_run40_eq (box17503_15_gram2256_run48_eq))))))

def box17503_15_gram2256 : Tree 11 := .close 52 0x205442935043509292a190a150a1a2514251a04121a0a980324093a84298a09840988295a2859184a9439052438182a08490918095a893a892a882a58295a94390435043905254a192a14381a251215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2256_checked : box17503_15_gram2256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2255_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2256_run (by decide +kernel)

private def box17503_15_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2255_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2257_run0 : Option (Grid 11) := box17503_15_gram2257_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2257_run0_eq : (box17503_15_gram2255_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram2257_run0 := by decide +kernel

private def box17503_15_gram2257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2257_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a891a8))).map Grid.toRows)
private def box17503_15_gram2257_run8 : Option (Grid 11) := box17503_15_gram2257_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2257_run8_eq : (box17503_15_gram2257_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251215095a891a8)) = box17503_15_gram2257_run8 := by decide +kernel

private theorem box17503_15_gram2257_run : box17503_15_gram2255_right.bind (run row17503Orientation.signs 16 0xa8418490905292a1a251215095a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram2257_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa8418490905292a1a251215095a891a851a850a89184a94384a140a1a381a081 box17503_15_gram2257_run0_eq (box17503_15_gram2257_run8_eq)

def box17503_15_gram2257 : Tree 11 := .close 16 0xa8418490905292a1a251215095a891a851a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2257_checked : box17503_15_gram2257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2255_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2257_run (by decide +kernel)

def box17503_15_gram2255 : Tree 11 := .split 5 0x93a8a943438184a1a381 8 10 (-47612569446528) box17503_15_gram2256 box17503_15_gram2257
private theorem box17503_15_gram2255_checked : box17503_15_gram2255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2254_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2255_run box17503_15_gram2255_left_eq box17503_15_gram2255_right_eq box17503_15_gram2256_checked box17503_15_gram2257_checked

private def box17503_15_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2254_right.bind (run row17503Orientation.signs 8 0x503193a851a4a943438193a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2258_run0 : Option (Grid 11) := box17503_15_gram2258_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2258_run0_eq : (box17503_15_gram2254_right.bind (run row17503Orientation.signs 8 0x503193a851a4a943438193a8a94384a140a1a381a081)) = box17503_15_gram2258_run0 := by decide +kernel

private def box17503_15_gram2258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2258_run0.bind (run row17503Orientation.signs 3 0x503193a851a4))).map Grid.toRows)
private def box17503_15_gram2258_run8 : Option (Grid 11) := box17503_15_gram2258_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2258_run8_eq : (box17503_15_gram2258_run0.bind (run row17503Orientation.signs 3 0x503193a851a4)) = box17503_15_gram2258_run8 := by decide +kernel

private theorem box17503_15_gram2258_run : box17503_15_gram2254_right.bind (run row17503Orientation.signs 11 0x503193a851a4a943438193a8a94384a140a1a381a081) = box17503_15_gram2258_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x503193a851a4a943438193a8a94384a140a1a381a081 box17503_15_gram2258_run0_eq (box17503_15_gram2258_run8_eq)

private def box17503_15_gram2258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2258_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2258_left : Option (Grid 11) := box17503_15_gram2258_leftRows.map Grid.ofRows
private theorem box17503_15_gram2258_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2258_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2258_left := by decide +kernel

private def box17503_15_gram2258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2258_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2258_right : Option (Grid 11) := box17503_15_gram2258_rightRows.map Grid.ofRows
private theorem box17503_15_gram2258_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2258_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2258_right := by decide +kernel

private def box17503_15_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2258_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a891a851a850a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2259_run0 : Option (Grid 11) := box17503_15_gram2259_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run0_eq : (box17503_15_gram2258_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a891a851a850a891a4a94384a1a381a081)) = box17503_15_gram2259_run0 := by decide +kernel

private def box17503_15_gram2259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2259_run8 : Option (Grid 11) := box17503_15_gram2259_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run8_eq : (box17503_15_gram2259_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a8)) = box17503_15_gram2259_run8 := by decide +kernel

private def box17503_15_gram2259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a1))).map Grid.toRows)
private def box17503_15_gram2259_run16 : Option (Grid 11) := box17503_15_gram2259_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run16_eq : (box17503_15_gram2259_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a1)) = box17503_15_gram2259_run16 := by decide +kernel

private def box17503_15_gram2259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a85098))).map Grid.toRows)
private def box17503_15_gram2259_run24 : Option (Grid 11) := box17503_15_gram2259_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run24_eq : (box17503_15_gram2259_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a85098)) = box17503_15_gram2259_run24 := by decide +kernel

private def box17503_15_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251))).map Grid.toRows)
private def box17503_15_gram2259_run32 : Option (Grid 11) := box17503_15_gram2259_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run32_eq : (box17503_15_gram2259_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251)) = box17503_15_gram2259_run32 := by decide +kernel

private def box17503_15_gram2259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5))).map Grid.toRows)
private def box17503_15_gram2259_run40 : Option (Grid 11) := box17503_15_gram2259_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run40_eq : (box17503_15_gram2259_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5)) = box17503_15_gram2259_run40 := by decide +kernel

private def box17503_15_gram2259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2259_run40.bind (run row17503Orientation.signs 6 0xa932a9413290a2809140a310))).map Grid.toRows)
private def box17503_15_gram2259_run48 : Option (Grid 11) := box17503_15_gram2259_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2259_run48_eq : (box17503_15_gram2259_run40.bind (run row17503Orientation.signs 6 0xa932a9413290a2809140a310)) = box17503_15_gram2259_run48 := by decide +kernel

private theorem box17503_15_gram2259_run : box17503_15_gram2258_left.bind (run row17503Orientation.signs 54 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a891a851a850a891a4a94384a1a381a081) = box17503_15_gram2259_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a891a851a850a891a4a94384a1a381a081 box17503_15_gram2259_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a8 box17503_15_gram2259_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a1 box17503_15_gram2259_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a85098 box17503_15_gram2259_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251 box17503_15_gram2259_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5 box17503_15_gram2259_run40_eq (box17503_15_gram2259_run48_eq))))))

def box17503_15_gram2259 : Tree 11 := .close 54 0xa932a9413290a2809140a310321082a993a892a832a8a098409882a5829591a4a943904390524381a2519251503184909180215095a893a892a8509882a5829591a451a4a9439043905254a192a14381a2515031215095a893a853a891a851a850a891a4a94384a1a381a081
private theorem box17503_15_gram2259_checked : box17503_15_gram2259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2258_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2259_run (by decide +kernel)

private def box17503_15_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2258_right.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2260_run0 : Option (Grid 11) := box17503_15_gram2260_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2260_run0_eq : (box17503_15_gram2258_right.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a851a850a891a4a94384a140a1a381a081)) = box17503_15_gram2260_run0 := by decide +kernel

private def box17503_15_gram2260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2260_run0.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram2260_run8 : Option (Grid 11) := box17503_15_gram2260_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2260_run8_eq : (box17503_15_gram2260_run0.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a8)) = box17503_15_gram2260_run8 := by decide +kernel

private def box17503_15_gram2260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2260_run8.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1))).map Grid.toRows)
private def box17503_15_gram2260_run16 : Option (Grid 11) := box17503_15_gram2260_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2260_run16_eq : (box17503_15_gram2260_run8.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1)) = box17503_15_gram2260_run16 := by decide +kernel

private def box17503_15_gram2260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2260_run16.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251))).map Grid.toRows)
private def box17503_15_gram2260_run24 : Option (Grid 11) := box17503_15_gram2260_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2260_run24_eq : (box17503_15_gram2260_run16.bind (run row17503Orientation.signs 8 0x20544293504354a192a150a140a1a251)) = box17503_15_gram2260_run24 := by decide +kernel

private theorem box17503_15_gram2260_run : box17503_15_gram2258_right.bind (run row17503Orientation.signs 32 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a851a850a891a4a94384a140a1a381a081) = box17503_15_gram2260_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a851a850a891a4a94384a140a1a381a081 box17503_15_gram2260_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a8 box17503_15_gram2260_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1 box17503_15_gram2260_run16_eq (box17503_15_gram2260_run24_eq)))

def box17503_15_gram2260 : Tree 11 := .close 32 0x20544293504354a192a150a140a1a251a04132402140431042104098905292a1a25142515031215095a893a853a891a851a850a891a4a94384a140a1a381a081
private theorem box17503_15_gram2260_checked : box17503_15_gram2260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2258_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2260_run (by decide +kernel)

def box17503_15_gram2258 : Tree 11 := .split 11 0x503193a851a4a943438193a8a94384a140a1a381a081 8 10 (-47612569446528) box17503_15_gram2259 box17503_15_gram2260
private theorem box17503_15_gram2258_checked : box17503_15_gram2258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2254_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2258_run box17503_15_gram2258_left_eq box17503_15_gram2258_right_eq box17503_15_gram2259_checked box17503_15_gram2260_checked

def box17503_15_gram2254 : Tree 11 := .split 9 0x954354a1438193a853a851a884a1a3818031 1 10 (145841692991968) box17503_15_gram2255 box17503_15_gram2258
private theorem box17503_15_gram2254_checked : box17503_15_gram2254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2253_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2254_run box17503_15_gram2254_left_eq box17503_15_gram2254_right_eq box17503_15_gram2255_checked box17503_15_gram2258_checked

private def box17503_15_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2253_right.bind (run row17503Orientation.signs 8 0x954354a193a853a891a851a8a381438184318031))).map Grid.toRows)
private def box17503_15_gram2261_run0 : Option (Grid 11) := box17503_15_gram2261_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2261_run0_eq : (box17503_15_gram2253_right.bind (run row17503Orientation.signs 8 0x954354a193a853a891a851a8a381438184318031)) = box17503_15_gram2261_run0 := by decide +kernel

private def box17503_15_gram2261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2261_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_15_gram2261_run8 : Option (Grid 11) := box17503_15_gram2261_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2261_run8_eq : (box17503_15_gram2261_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_15_gram2261_run8 := by decide +kernel

private theorem box17503_15_gram2261_run : box17503_15_gram2253_right.bind (run row17503Orientation.signs 10 0x954354a193a853a891a851a8a381438184318031) = box17503_15_gram2261_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a193a853a891a851a8a381438184318031 box17503_15_gram2261_run0_eq (box17503_15_gram2261_run8_eq)

private def box17503_15_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2261_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2261_left : Option (Grid 11) := box17503_15_gram2261_leftRows.map Grid.ofRows
private theorem box17503_15_gram2261_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2261_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2261_left := by decide +kernel

private def box17503_15_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2261_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2261_right : Option (Grid 11) := box17503_15_gram2261_rightRows.map Grid.ofRows
private theorem box17503_15_gram2261_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2261_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2261_right := by decide +kernel

private def box17503_15_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2261_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a851a884a1a941))).map Grid.toRows)
private def box17503_15_gram2262_run0 : Option (Grid 11) := box17503_15_gram2262_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2262_run0_eq : (box17503_15_gram2261_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a851a884a1a941)) = box17503_15_gram2262_run0 := by decide +kernel

private theorem box17503_15_gram2262_run : box17503_15_gram2261_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a851a884a1a941) = box17503_15_gram2262_run0 :=
  box17503_15_gram2262_run0_eq

private def box17503_15_gram2262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2262_run0 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2262_left : Option (Grid 11) := box17503_15_gram2262_leftRows.map Grid.ofRows
private theorem box17503_15_gram2262_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2262_run0 0 0 8 10 (-47612569446528) false = box17503_15_gram2262_left := by decide +kernel

private def box17503_15_gram2262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2262_run0 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2262_right : Option (Grid 11) := box17503_15_gram2262_rightRows.map Grid.ofRows
private theorem box17503_15_gram2262_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2262_run0 0 0 8 10 (-47612569446528) true = box17503_15_gram2262_right := by decide +kernel

private def box17503_15_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2262_left.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a893a853a891a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_15_gram2263_run0 : Option (Grid 11) := box17503_15_gram2263_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2263_run0_eq : (box17503_15_gram2262_left.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a893a853a891a851a850a8a943a381a081)) = box17503_15_gram2263_run0 := by decide +kernel

private def box17503_15_gram2263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2263_run0.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a8))).map Grid.toRows)
private def box17503_15_gram2263_run8 : Option (Grid 11) := box17503_15_gram2263_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2263_run8_eq : (box17503_15_gram2263_run0.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a8)) = box17503_15_gram2263_run8 := by decide +kernel

private def box17503_15_gram2263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2263_run8.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043))).map Grid.toRows)
private def box17503_15_gram2263_run16 : Option (Grid 11) := box17503_15_gram2263_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2263_run16_eq : (box17503_15_gram2263_run8.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043)) = box17503_15_gram2263_run16 := by decide +kernel

private def box17503_15_gram2263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2263_run16.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a89052))).map Grid.toRows)
private def box17503_15_gram2263_run24 : Option (Grid 11) := box17503_15_gram2263_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2263_run24_eq : (box17503_15_gram2263_run16.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a89052)) = box17503_15_gram2263_run24 := by decide +kernel

private def box17503_15_gram2263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2263_run24.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a051))).map Grid.toRows)
private def box17503_15_gram2263_run32 : Option (Grid 11) := box17503_15_gram2263_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2263_run32_eq : (box17503_15_gram2263_run24.bind (run row17503Orientation.signs 8 0x20544293509292a140a1a2514251a051)) = box17503_15_gram2263_run32 := by decide +kernel

private theorem box17503_15_gram2263_run : box17503_15_gram2262_left.bind (run row17503Orientation.signs 40 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a893a853a891a851a850a8a943a381a081) = box17503_15_gram2263_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a893a853a891a851a850a8a943a381a081 box17503_15_gram2263_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a8 box17503_15_gram2263_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043 box17503_15_gram2263_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x20544293509292a140a1a2514251a0519031502191302130321032a993a89052 box17503_15_gram2263_run24_eq (box17503_15_gram2263_run32_eq))))

def box17503_15_gram2263 : Tree 11 := .close 40 0x20544293509292a140a1a2514251a0519031502191302130321032a993a890524351a2519251a9419180215050989043905254a192a140a1a2515031215095a893a853a891a851a850a8a943a381a081
private theorem box17503_15_gram2263_checked : box17503_15_gram2263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2262_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2263_run (by decide +kernel)

private def box17503_15_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2262_right.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2264_run0 : Option (Grid 11) := box17503_15_gram2264_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2264_run0_eq : (box17503_15_gram2262_right.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram2264_run0 := by decide +kernel

private def box17503_15_gram2264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2264_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a8))).map Grid.toRows)
private def box17503_15_gram2264_run8 : Option (Grid 11) := box17503_15_gram2264_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2264_run8_eq : (box17503_15_gram2264_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a8)) = box17503_15_gram2264_run8 := by decide +kernel

private def box17503_15_gram2264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2264_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a94390439052))).map Grid.toRows)
private def box17503_15_gram2264_run16 : Option (Grid 11) := box17503_15_gram2264_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2264_run16_eq : (box17503_15_gram2264_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a94390439052)) = box17503_15_gram2264_run16 := by decide +kernel

private def box17503_15_gram2264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2264_run16.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a9418490918021504310))).map Grid.toRows)
private def box17503_15_gram2264_run24 : Option (Grid 11) := box17503_15_gram2264_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2264_run24_eq : (box17503_15_gram2264_run16.bind (run row17503Orientation.signs 8 0x321032a993a8a384215442939243a2514251a9418490918021504310)) = box17503_15_gram2264_run24 := by decide +kernel

private def box17503_15_gram2264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2264_run24.bind (run row17503Orientation.signs 6 0x321032a993a8a38421544293))).map Grid.toRows)
private def box17503_15_gram2264_run32 : Option (Grid 11) := box17503_15_gram2264_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2264_run32_eq : (box17503_15_gram2264_run24.bind (run row17503Orientation.signs 6 0x321032a993a8a38421544293)) = box17503_15_gram2264_run32 := by decide +kernel

private theorem box17503_15_gram2264_run : box17503_15_gram2262_right.bind (run row17503Orientation.signs 38 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081) = box17503_15_gram2264_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081 box17503_15_gram2264_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a8 box17503_15_gram2264_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a94390439052 box17503_15_gram2264_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a8a384215442939243a2514251a9418490918021504310 box17503_15_gram2264_run24_eq (box17503_15_gram2264_run32_eq))))

def box17503_15_gram2264 : Tree 11 := .close 38 0x321032a993a8a384215442939243a2514251a94184909180215043104210321093a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2264_checked : box17503_15_gram2264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2262_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2264_run (by decide +kernel)

def box17503_15_gram2262 : Tree 11 := .split 8 0x93a8a9434381503193a851a884a1a941 8 10 (-47612569446528) box17503_15_gram2263 box17503_15_gram2264
private theorem box17503_15_gram2262_checked : box17503_15_gram2262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2261_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2262_run box17503_15_gram2262_left_eq box17503_15_gram2262_right_eq box17503_15_gram2263_checked box17503_15_gram2264_checked

private def box17503_15_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2261_right.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a891a451a475a184a154a1a381a251a941))).map Grid.toRows)
private def box17503_15_gram2265_run0 : Option (Grid 11) := box17503_15_gram2265_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2265_run0_eq : (box17503_15_gram2261_right.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a891a451a475a184a154a1a381a251a941)) = box17503_15_gram2265_run0 := by decide +kernel

private def box17503_15_gram2265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2265_run0.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a8))).map Grid.toRows)
private def box17503_15_gram2265_run8 : Option (Grid 11) := box17503_15_gram2265_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2265_run8_eq : (box17503_15_gram2265_run0.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a8)) = box17503_15_gram2265_run8 := by decide +kernel

private def box17503_15_gram2265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2265_run8.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a15081))).map Grid.toRows)
private def box17503_15_gram2265_run16 : Option (Grid 11) := box17503_15_gram2265_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2265_run16_eq : (box17503_15_gram2265_run8.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a15081)) = box17503_15_gram2265_run16 := by decide +kernel

private def box17503_15_gram2265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2265_run16.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a9439243))).map Grid.toRows)
private def box17503_15_gram2265_run24 : Option (Grid 11) := box17503_15_gram2265_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2265_run24_eq : (box17503_15_gram2265_run16.bind (run row17503Orientation.signs 8 0x312032542154429392434381321093a8429684a5a9439243)) = box17503_15_gram2265_run24 := by decide +kernel

private def box17503_15_gram2265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2265_run24.bind (run row17503Orientation.signs 4 0x3120325421544293))).map Grid.toRows)
private def box17503_15_gram2265_run32 : Option (Grid 11) := box17503_15_gram2265_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2265_run32_eq : (box17503_15_gram2265_run24.bind (run row17503Orientation.signs 4 0x3120325421544293)) = box17503_15_gram2265_run32 := by decide +kernel

private theorem box17503_15_gram2265_run : box17503_15_gram2261_right.bind (run row17503Orientation.signs 36 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a891a451a475a184a154a1a381a251a941) = box17503_15_gram2265_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a891a451a475a184a154a1a381a251a941 box17503_15_gram2265_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a8 box17503_15_gram2265_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a15081 box17503_15_gram2265_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312032542154429392434381321093a8429684a5a9439243 box17503_15_gram2265_run24_eq (box17503_15_gram2265_run32_eq))))

def box17503_15_gram2265 : Tree 11 := .close 36 0x312032542154429392434381321093a8429684a5a94392436451435142512150619454a192a150816571503164a993a853a891a861a851a891a451a475a184a154a1a381a251a941
private theorem box17503_15_gram2265_checked : box17503_15_gram2265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2261_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2265_run (by decide +kernel)

def box17503_15_gram2261 : Tree 11 := .split 10 0x954354a193a853a891a851a8a381438184318031 1 10 (145841692991968) box17503_15_gram2262 box17503_15_gram2265
private theorem box17503_15_gram2261_checked : box17503_15_gram2261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2253_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2261_run box17503_15_gram2261_left_eq box17503_15_gram2261_right_eq box17503_15_gram2262_checked box17503_15_gram2265_checked

def box17503_15_gram2253 : Tree 11 := .split 2 0x9031a941 1 8 (189161105121101) box17503_15_gram2254 box17503_15_gram2261
private theorem box17503_15_gram2253_checked : box17503_15_gram2253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2252_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2253_run box17503_15_gram2253_left_eq box17503_15_gram2253_right_eq box17503_15_gram2254_checked box17503_15_gram2261_checked

private def box17503_15_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2252_right.bind (run row17503Orientation.signs 3 0x93a8a94184a1))).map Grid.toRows)
private def box17503_15_gram2266_run0 : Option (Grid 11) := box17503_15_gram2266_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2266_run0_eq : (box17503_15_gram2252_right.bind (run row17503Orientation.signs 3 0x93a8a94184a1)) = box17503_15_gram2266_run0 := by decide +kernel

private theorem box17503_15_gram2266_run : box17503_15_gram2252_right.bind (run row17503Orientation.signs 3 0x93a8a94184a1) = box17503_15_gram2266_run0 :=
  box17503_15_gram2266_run0_eq

private def box17503_15_gram2266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2266_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2266_left : Option (Grid 11) := box17503_15_gram2266_leftRows.map Grid.ofRows
private theorem box17503_15_gram2266_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2266_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2266_left := by decide +kernel

private def box17503_15_gram2266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2266_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2266_right : Option (Grid 11) := box17503_15_gram2266_rightRows.map Grid.ofRows
private theorem box17503_15_gram2266_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2266_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2266_right := by decide +kernel

private def box17503_15_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2266_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438151a884a1a381508190318031))).map Grid.toRows)
private def box17503_15_gram2267_run0 : Option (Grid 11) := box17503_15_gram2267_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2267_run0_eq : (box17503_15_gram2266_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438151a884a1a381508190318031)) = box17503_15_gram2267_run0 := by decide +kernel

private def box17503_15_gram2267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2267_run0.bind (run row17503Orientation.signs 3 0x93a8a94393a8))).map Grid.toRows)
private def box17503_15_gram2267_run8 : Option (Grid 11) := box17503_15_gram2267_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2267_run8_eq : (box17503_15_gram2267_run0.bind (run row17503Orientation.signs 3 0x93a8a94393a8)) = box17503_15_gram2267_run8 := by decide +kernel

private theorem box17503_15_gram2267_run : box17503_15_gram2266_left.bind (run row17503Orientation.signs 11 0x93a8a94393a8a943438151a884a1a381508190318031) = box17503_15_gram2267_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a94393a8a943438151a884a1a381508190318031 box17503_15_gram2267_run0_eq (box17503_15_gram2267_run8_eq)

private def box17503_15_gram2267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2267_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2267_left : Option (Grid 11) := box17503_15_gram2267_leftRows.map Grid.ofRows
private theorem box17503_15_gram2267_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2267_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2267_left := by decide +kernel

private def box17503_15_gram2267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2267_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2267_right : Option (Grid 11) := box17503_15_gram2267_rightRows.map Grid.ofRows
private theorem box17503_15_gram2267_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2267_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2267_right := by decide +kernel

private def box17503_15_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2267_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381))).map Grid.toRows)
private def box17503_15_gram2268_run0 : Option (Grid 11) := box17503_15_gram2268_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2268_run0_eq : (box17503_15_gram2267_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a884a1a381)) = box17503_15_gram2268_run0 := by decide +kernel

private def box17503_15_gram2268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2268_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_15_gram2268_run8 : Option (Grid 11) := box17503_15_gram2268_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2268_run8_eq : (box17503_15_gram2268_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_15_gram2268_run8 := by decide +kernel

private theorem box17503_15_gram2268_run : box17503_15_gram2267_left.bind (run row17503Orientation.signs 10 0x93a8a943954354a1438193a853a851a884a1a381) = box17503_15_gram2268_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a943954354a1438193a853a851a884a1a381 box17503_15_gram2268_run0_eq (box17503_15_gram2268_run8_eq)

private def box17503_15_gram2268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2268_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2268_left : Option (Grid 11) := box17503_15_gram2268_leftRows.map Grid.ofRows
private theorem box17503_15_gram2268_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2268_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2268_left := by decide +kernel

private def box17503_15_gram2268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2268_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2268_right : Option (Grid 11) := box17503_15_gram2268_rightRows.map Grid.ofRows
private theorem box17503_15_gram2268_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2268_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2268_right := by decide +kernel

private def box17503_15_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2268_left.bind (run row17503Orientation.signs 8 0x8410409880944093905292a1a251215095a893a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2269_run0 : Option (Grid 11) := box17503_15_gram2269_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2269_run0_eq : (box17503_15_gram2268_left.bind (run row17503Orientation.signs 8 0x8410409880944093905292a1a251215095a893a850a89184a94384a140a1a381a081)) = box17503_15_gram2269_run0 := by decide +kernel

private def box17503_15_gram2269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2269_run0.bind (run row17503Orientation.signs 8 0x8410409880944093905292a1a251215095a8))).map Grid.toRows)
private def box17503_15_gram2269_run8 : Option (Grid 11) := box17503_15_gram2269_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2269_run8_eq : (box17503_15_gram2269_run0.bind (run row17503Orientation.signs 8 0x8410409880944093905292a1a251215095a8)) = box17503_15_gram2269_run8 := by decide +kernel

private def box17503_15_gram2269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2269_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram2269_run16 : Option (Grid 11) := box17503_15_gram2269_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2269_run16_eq : (box17503_15_gram2269_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram2269_run16 := by decide +kernel

private theorem box17503_15_gram2269_run : box17503_15_gram2268_left.bind (run row17503Orientation.signs 17 0x8410409880944093905292a1a251215095a893a850a89184a94384a140a1a381a081) = box17503_15_gram2269_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8410409880944093905292a1a251215095a893a850a89184a94384a140a1a381a081 box17503_15_gram2269_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409880944093905292a1a251215095a8 box17503_15_gram2269_run8_eq (box17503_15_gram2269_run16_eq))

def box17503_15_gram2269 : Tree 11 := .close 17 0x8410409880944093905292a1a251215095a893a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2269_checked : box17503_15_gram2269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2268_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2269_run (by decide +kernel)

private def box17503_15_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2268_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2270_run0 : Option (Grid 11) := box17503_15_gram2270_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2270_run0_eq : (box17503_15_gram2268_right.bind (run row17503Orientation.signs 8 0x8490905292a1a251215095a850a8a94384a140a1a381a081)) = box17503_15_gram2270_run0 := by decide +kernel

private def box17503_15_gram2270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2270_run0.bind (run row17503Orientation.signs 4 0x8490905292a1a251))).map Grid.toRows)
private def box17503_15_gram2270_run8 : Option (Grid 11) := box17503_15_gram2270_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2270_run8_eq : (box17503_15_gram2270_run0.bind (run row17503Orientation.signs 4 0x8490905292a1a251)) = box17503_15_gram2270_run8 := by decide +kernel

private theorem box17503_15_gram2270_run : box17503_15_gram2268_right.bind (run row17503Orientation.signs 12 0x8490905292a1a251215095a850a8a94384a140a1a381a081) = box17503_15_gram2270_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8490905292a1a251215095a850a8a94384a140a1a381a081 box17503_15_gram2270_run0_eq (box17503_15_gram2270_run8_eq)

def box17503_15_gram2270 : Tree 11 := .close 12 0x8490905292a1a251215095a850a8a94384a140a1a381a081
private theorem box17503_15_gram2270_checked : box17503_15_gram2270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2268_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2270_run (by decide +kernel)

def box17503_15_gram2268 : Tree 11 := .split 10 0x93a8a943954354a1438193a853a851a884a1a381 8 10 (-35333929003348) box17503_15_gram2269 box17503_15_gram2270
private theorem box17503_15_gram2268_checked : box17503_15_gram2268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2267_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2268_run box17503_15_gram2268_left_eq box17503_15_gram2268_right_eq box17503_15_gram2269_checked box17503_15_gram2270_checked

private def box17503_15_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2267_right.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2271_run0 : Option (Grid 11) := box17503_15_gram2271_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run0_eq : (box17503_15_gram2267_right.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_15_gram2271_run0 := by decide +kernel

private def box17503_15_gram2271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a8))).map Grid.toRows)
private def box17503_15_gram2271_run8 : Option (Grid 11) := box17503_15_gram2271_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run8_eq : (box17503_15_gram2271_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a8)) = box17503_15_gram2271_run8 := by decide +kernel

private def box17503_15_gram2271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run8.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4))).map Grid.toRows)
private def box17503_15_gram2271_run16 : Option (Grid 11) := box17503_15_gram2271_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run16_eq : (box17503_15_gram2271_run8.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4)) = box17503_15_gram2271_run16 := by decide +kernel

private def box17503_15_gram2271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run16.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a89285))).map Grid.toRows)
private def box17503_15_gram2271_run24 : Option (Grid 11) := box17503_15_gram2271_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run24_eq : (box17503_15_gram2271_run16.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a89285)) = box17503_15_gram2271_run24 := by decide +kernel

private def box17503_15_gram2271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run24.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0))).map Grid.toRows)
private def box17503_15_gram2271_run32 : Option (Grid 11) := box17503_15_gram2271_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run32_eq : (box17503_15_gram2271_run24.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0)) = box17503_15_gram2271_run32 := by decide +kernel

private def box17503_15_gram2271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run32.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a0418490))).map Grid.toRows)
private def box17503_15_gram2271_run40 : Option (Grid 11) := box17503_15_gram2271_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run40_eq : (box17503_15_gram2271_run32.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a0418490)) = box17503_15_gram2271_run40 := by decide +kernel

private def box17503_15_gram2271_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run40.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a09840989285))).map Grid.toRows)
private def box17503_15_gram2271_run48 : Option (Grid 11) := box17503_15_gram2271_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run48_eq : (box17503_15_gram2271_run40.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a09840989285)) = box17503_15_gram2271_run48 := by decide +kernel

private def box17503_15_gram2271_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run48.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a041))).map Grid.toRows)
private def box17503_15_gram2271_run56 : Option (Grid 11) := box17503_15_gram2271_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run56_eq : (box17503_15_gram2271_run48.bind (run row17503Orientation.signs 8 0xa8408410a09840988094905250a140a1a941a041)) = box17503_15_gram2271_run56 := by decide +kernel

private def box17503_15_gram2271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2271_run56.bind (run row17503Orientation.signs 2 0xa8408410))).map Grid.toRows)
private def box17503_15_gram2271_run64 : Option (Grid 11) := box17503_15_gram2271_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2271_run64_eq : (box17503_15_gram2271_run56.bind (run row17503Orientation.signs 2 0xa8408410)) = box17503_15_gram2271_run64 := by decide +kernel

private theorem box17503_15_gram2271_run : box17503_15_gram2267_right.bind (run row17503Orientation.signs 66 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a850a851a4a94384a154a140a1a381a081) = box17503_15_gram2271_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a850a851a4a94384a154a140a1a381a081 box17503_15_gram2271_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a8 box17503_15_gram2271_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4 box17503_15_gram2271_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a89285 box17503_15_gram2271_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0 box17503_15_gram2271_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a0418490 box17503_15_gram2271_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a09840989285 box17503_15_gram2271_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa8408410a09840988094905250a140a1a941a041 box17503_15_gram2271_run56_eq (box17503_15_gram2271_run64_eq))))))))

def box17503_15_gram2271 : Tree 11 := .close 66 0xa8408410a09840988094905250a140a1a941a04184909180913095a850a8a098409892859184a9439043905240a14381a041849095a893a840989285a9439052438182a0849092859052a25182a095a893a8928551a4a94354a1a25182a095a893a851a4a943954354a14381a25193a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_15_gram2271_checked : box17503_15_gram2271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2267_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2271_run (by decide +kernel)

def box17503_15_gram2267 : Tree 11 := .split 11 0x93a8a94393a8a943438151a884a1a381508190318031 1 10 (145841692991968) box17503_15_gram2268 box17503_15_gram2271
private theorem box17503_15_gram2267_checked : box17503_15_gram2267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2266_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2267_run box17503_15_gram2267_left_eq box17503_15_gram2267_right_eq box17503_15_gram2268_checked box17503_15_gram2271_checked

private def box17503_15_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2266_right.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a853a851a8a94384a1a381438150818031))).map Grid.toRows)
private def box17503_15_gram2272_run0 : Option (Grid 11) := box17503_15_gram2272_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2272_run0_eq : (box17503_15_gram2266_right.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a853a851a8a94384a1a381438150818031)) = box17503_15_gram2272_run0 := by decide +kernel

private def box17503_15_gram2272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2272_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a8))).map Grid.toRows)
private def box17503_15_gram2272_run8 : Option (Grid 11) := box17503_15_gram2272_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2272_run8_eq : (box17503_15_gram2272_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a8)) = box17503_15_gram2272_run8 := by decide +kernel

private def box17503_15_gram2272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2272_run8.bind (run row17503Orientation.signs 7 0x928595a893a882a5a943a2519031))).map Grid.toRows)
private def box17503_15_gram2272_run16 : Option (Grid 11) := box17503_15_gram2272_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2272_run16_eq : (box17503_15_gram2272_run8.bind (run row17503Orientation.signs 7 0x928595a893a882a5a943a2519031)) = box17503_15_gram2272_run16 := by decide +kernel

private theorem box17503_15_gram2272_run : box17503_15_gram2266_right.bind (run row17503Orientation.signs 23 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a853a851a8a94384a1a381438150818031) = box17503_15_gram2272_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a853a851a8a94384a1a381438150818031 box17503_15_gram2272_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a8 box17503_15_gram2272_run8_eq (box17503_15_gram2272_run16_eq))

private def box17503_15_gram2272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2272_run16 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2272_left : Option (Grid 11) := box17503_15_gram2272_leftRows.map Grid.ofRows
private theorem box17503_15_gram2272_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2272_run16 0 0 1 10 (145841692991968) false = box17503_15_gram2272_left := by decide +kernel

private def box17503_15_gram2272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2272_run16 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2272_right : Option (Grid 11) := box17503_15_gram2272_rightRows.map Grid.ofRows
private theorem box17503_15_gram2272_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2272_run16 0 0 1 10 (145841692991968) true = box17503_15_gram2272_right := by decide +kernel

private def box17503_15_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2272_left.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2273_run0 : Option (Grid 11) := box17503_15_gram2273_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run0_eq : (box17503_15_gram2272_left.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251)) = box17503_15_gram2273_run0 := by decide +kernel

private def box17503_15_gram2273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run0.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram2273_run8 : Option (Grid 11) := box17503_15_gram2273_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run8_eq : (box17503_15_gram2273_run0.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a8)) = box17503_15_gram2273_run8 := by decide +kernel

private def box17503_15_gram2273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run8.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a1))).map Grid.toRows)
private def box17503_15_gram2273_run16 : Option (Grid 11) := box17503_15_gram2273_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run16_eq : (box17503_15_gram2273_run8.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a1)) = box17503_15_gram2273_run16 := by decide +kernel

private def box17503_15_gram2273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run16.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052))).map Grid.toRows)
private def box17503_15_gram2273_run24 : Option (Grid 11) := box17503_15_gram2273_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run24_eq : (box17503_15_gram2273_run16.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052)) = box17503_15_gram2273_run24 := by decide +kernel

private def box17503_15_gram2273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run24.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a9439052))).map Grid.toRows)
private def box17503_15_gram2273_run32 : Option (Grid 11) := box17503_15_gram2273_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run32_eq : (box17503_15_gram2273_run24.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a9439052)) = box17503_15_gram2273_run32 := by decide +kernel

private def box17503_15_gram2273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run32.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a943))).map Grid.toRows)
private def box17503_15_gram2273_run40 : Option (Grid 11) := box17503_15_gram2273_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run40_eq : (box17503_15_gram2273_run32.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a943)) = box17503_15_gram2273_run40 := by decide +kernel

private def box17503_15_gram2273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run40.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a9439052))).map Grid.toRows)
private def box17503_15_gram2273_run48 : Option (Grid 11) := box17503_15_gram2273_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run48_eq : (box17503_15_gram2273_run40.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a9439052)) = box17503_15_gram2273_run48 := by decide +kernel

private def box17503_15_gram2273_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run48.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251))).map Grid.toRows)
private def box17503_15_gram2273_run56 : Option (Grid 11) := box17503_15_gram2273_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run56_eq : (box17503_15_gram2273_run48.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251)) = box17503_15_gram2273_run56 := by decide +kernel

private def box17503_15_gram2273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run56.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a310))).map Grid.toRows)
private def box17503_15_gram2273_run64 : Option (Grid 11) := box17503_15_gram2273_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run64_eq : (box17503_15_gram2273_run56.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a310)) = box17503_15_gram2273_run64 := by decide +kernel

private def box17503_15_gram2273_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run64.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1))).map Grid.toRows)
private def box17503_15_gram2273_run72 : Option (Grid 11) := box17503_15_gram2273_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run72_eq : (box17503_15_gram2273_run64.bind (run row17503Orientation.signs 8 0x20544293504132903240421093a890a84098905292a150a1)) = box17503_15_gram2273_run72 := by decide +kernel

private def box17503_15_gram2273_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2273_run72.bind (run row17503Orientation.signs 4 0x2054429350413290))).map Grid.toRows)
private def box17503_15_gram2273_run80 : Option (Grid 11) := box17503_15_gram2273_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2273_run80_eq : (box17503_15_gram2273_run72.bind (run row17503Orientation.signs 4 0x2054429350413290)) = box17503_15_gram2273_run80 := by decide +kernel

private theorem box17503_15_gram2273_run : box17503_15_gram2272_left.bind (run row17503Orientation.signs 84 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251) = box17503_15_gram2273_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251 box17503_15_gram2273_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a8 box17503_15_gram2273_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a1 box17503_15_gram2273_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052 box17503_15_gram2273_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a9439052 box17503_15_gram2273_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a943 box17503_15_gram2273_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a9439052 box17503_15_gram2273_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251 box17503_15_gram2273_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a310 box17503_15_gram2273_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x20544293504132903240421093a890a84098905292a150a1 box17503_15_gram2273_run72_eq (box17503_15_gram2273_run80_eq))))))))))

def box17503_15_gram2273 : Tree 11 := .close 84 0x20544293504132903240421093a890a84098905292a150a1a2514251a941a04121a091809130a31095a84098a9439043905250a14381a251a04121a0849095a840989285a94390524381a041849095a893a840989285a94390524381849095a893a882a5a94390524381a25121a0849095a89285a9439052a25121a095a893a882a59285a94354a14381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251
private theorem box17503_15_gram2273_checked : box17503_15_gram2273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2272_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2273_run (by decide +kernel)

private def box17503_15_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2272_right.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a893a851a851a4a94384a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram2274_run0 : Option (Grid 11) := box17503_15_gram2274_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2274_run0_eq : (box17503_15_gram2272_right.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a893a851a851a4a94384a154a1a381a081)) = box17503_15_gram2274_run0 := by decide +kernel

private def box17503_15_gram2274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2274_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a8))).map Grid.toRows)
private def box17503_15_gram2274_run8 : Option (Grid 11) := box17503_15_gram2274_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2274_run8_eq : (box17503_15_gram2274_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a8)) = box17503_15_gram2274_run8 := by decide +kernel

private def box17503_15_gram2274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2274_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043))).map Grid.toRows)
private def box17503_15_gram2274_run16 : Option (Grid 11) := box17503_15_gram2274_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2274_run16_eq : (box17503_15_gram2274_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043)) = box17503_15_gram2274_run16 := by decide +kernel

private def box17503_15_gram2274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2274_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150))).map Grid.toRows)
private def box17503_15_gram2274_run24 : Option (Grid 11) := box17503_15_gram2274_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2274_run24_eq : (box17503_15_gram2274_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a140a14381a251a051954150415031849091802150)) = box17503_15_gram2274_run24 := by decide +kernel

private def box17503_15_gram2274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2274_run24.bind (run row17503Orientation.signs 7 0x409880944093905292a140a14381))).map Grid.toRows)
private def box17503_15_gram2274_run32 : Option (Grid 11) := box17503_15_gram2274_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2274_run32_eq : (box17503_15_gram2274_run24.bind (run row17503Orientation.signs 7 0x409880944093905292a140a14381)) = box17503_15_gram2274_run32 := by decide +kernel

private theorem box17503_15_gram2274_run : box17503_15_gram2272_right.bind (run row17503Orientation.signs 39 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a893a851a851a4a94384a154a1a381a081) = box17503_15_gram2274_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a893a851a851a4a94384a154a1a381a081 box17503_15_gram2274_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a8 box17503_15_gram2274_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043 box17503_15_gram2274_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x409880944093905292a140a14381a251a051954150415031849091802150 box17503_15_gram2274_run24_eq (box17503_15_gram2274_run32_eq))))

def box17503_15_gram2274 : Tree 11 := .close 39 0x409880944093905292a140a14381a251a051954150415031849091802150913093a8409884a591a451a4a9439043905254a140a143815081a051503195a893a851a851a4a94384a154a1a381a081
private theorem box17503_15_gram2274_checked : box17503_15_gram2274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2272_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2274_run (by decide +kernel)

def box17503_15_gram2272 : Tree 11 := .split 23 0x928595a893a882a5a943a2519031215093a8a943954354a14381503193a853a851a8a94384a1a381438150818031 1 10 (145841692991968) box17503_15_gram2273 box17503_15_gram2274
private theorem box17503_15_gram2272_checked : box17503_15_gram2272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2266_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2272_run box17503_15_gram2272_left_eq box17503_15_gram2272_right_eq box17503_15_gram2273_checked box17503_15_gram2274_checked

def box17503_15_gram2266 : Tree 11 := .split 3 0x93a8a94184a1 1 8 (189161105121101) box17503_15_gram2267 box17503_15_gram2272
private theorem box17503_15_gram2266_checked : box17503_15_gram2266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2252_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2266_run box17503_15_gram2266_left_eq box17503_15_gram2266_right_eq box17503_15_gram2267_checked box17503_15_gram2272_checked

def box17503_15_gram2252 : Tree 11 := .split 5 0x938191a891a451a4a371 8 10 (-41473249224938) box17503_15_gram2253 box17503_15_gram2266
theorem box17503_15_gram2252_checked : box17503_15_gram2252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2220_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2252_run box17503_15_gram2252_left_eq box17503_15_gram2252_right_eq box17503_15_gram2253_checked box17503_15_gram2266_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

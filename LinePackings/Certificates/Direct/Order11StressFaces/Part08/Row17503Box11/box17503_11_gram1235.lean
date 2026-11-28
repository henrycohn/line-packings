module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1235_run : box17503_11_gram1234_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1234_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1234_left

private def box17503_11_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1234_left 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1235_left : Option (Grid 11) := box17503_11_gram1235_leftRows.map Grid.ofRows
private theorem box17503_11_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1234_left 0 0 1 10 (112041907122222) false = box17503_11_gram1235_left := by decide +kernel

private def box17503_11_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1234_left 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1235_right : Option (Grid 11) := box17503_11_gram1235_rightRows.map Grid.ofRows
private theorem box17503_11_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1234_left 0 0 1 10 (112041907122222) true = box17503_11_gram1235_right := by decide +kernel

private def box17503_11_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1235_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram1236_run0 : Option (Grid 11) := box17503_11_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1236_run0_eq : (box17503_11_gram1235_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram1236_run0 := by decide +kernel

private theorem box17503_11_gram1236_run : box17503_11_gram1235_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram1236_run0 :=
  box17503_11_gram1236_run0_eq

private def box17503_11_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1236_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1236_left : Option (Grid 11) := box17503_11_gram1236_leftRows.map Grid.ofRows
private theorem box17503_11_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1236_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1236_left := by decide +kernel

private def box17503_11_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1236_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1236_right : Option (Grid 11) := box17503_11_gram1236_rightRows.map Grid.ofRows
private theorem box17503_11_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1236_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1236_right := by decide +kernel

private def box17503_11_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1236_left.bind (run row17503Orientation.signs 6 0x87a582a575a1a25191a851a8))).map Grid.toRows)
private def box17503_11_gram1237_run0 : Option (Grid 11) := box17503_11_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1237_run0_eq : (box17503_11_gram1236_left.bind (run row17503Orientation.signs 6 0x87a582a575a1a25191a851a8)) = box17503_11_gram1237_run0 := by decide +kernel

private theorem box17503_11_gram1237_run : box17503_11_gram1236_left.bind (run row17503Orientation.signs 6 0x87a582a575a1a25191a851a8) = box17503_11_gram1237_run0 :=
  box17503_11_gram1237_run0_eq

private def box17503_11_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1237_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1237_left : Option (Grid 11) := box17503_11_gram1237_leftRows.map Grid.ofRows
private theorem box17503_11_gram1237_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1237_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1237_left := by decide +kernel

private def box17503_11_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1237_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1237_right : Option (Grid 11) := box17503_11_gram1237_rightRows.map Grid.ofRows
private theorem box17503_11_gram1237_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1237_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1237_right := by decide +kernel

private def box17503_11_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1237_left.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a850a8918487a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1238_run0 : Option (Grid 11) := box17503_11_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1238_run0_eq : (box17503_11_gram1237_left.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a850a8918487a184a1a3819381a0818031)) = box17503_11_gram1238_run0 := by decide +kernel

private def box17503_11_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1238_run0.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a8))).map Grid.toRows)
private def box17503_11_gram1238_run8 : Option (Grid 11) := box17503_11_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1238_run8_eq : (box17503_11_gram1238_run0.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a8)) = box17503_11_gram1238_run8 := by decide +kernel

private def box17503_11_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1238_run8.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a981))).map Grid.toRows)
private def box17503_11_gram1238_run16 : Option (Grid 11) := box17503_11_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1238_run16_eq : (box17503_11_gram1238_run8.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a981)) = box17503_11_gram1238_run16 := by decide +kernel

private def box17503_11_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1238_run16.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a0))).map Grid.toRows)
private def box17503_11_gram1238_run24 : Option (Grid 11) := box17503_11_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1238_run24_eq : (box17503_11_gram1238_run16.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a0)) = box17503_11_gram1238_run24 := by decide +kernel

private def box17503_11_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1238_run24.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276))).map Grid.toRows)
private def box17503_11_gram1238_run32 : Option (Grid 11) := box17503_11_gram1238_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1238_run32_eq : (box17503_11_gram1238_run24.bind (run row17503Orientation.signs 8 0x972192a0a94021a9409821a772969276)) = box17503_11_gram1238_run32 := by decide +kernel

private theorem box17503_11_gram1238_run : box17503_11_gram1237_left.bind (run row17503Orientation.signs 40 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a850a8918487a184a1a3819381a0818031) = box17503_11_gram1238_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a850a8918487a184a1a3819381a0818031 box17503_11_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a8 box17503_11_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a981 box17503_11_gram1238_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a0 box17503_11_gram1238_run24_eq (box17503_11_gram1238_run32_eq))))

def box17503_11_gram1238 : Tree 11 := .close 40 0x972192a0a94021a9409821a772969276a28592859762905292a1725182a021a07296a28592859084954375a154a1a9819781938143814081903182a053a851a850a8918487a184a1a3819381a0818031
private theorem box17503_11_gram1238_checked : box17503_11_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1237_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1238_run (by decide +kernel)

private def box17503_11_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1237_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a98143814081903182a051a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_11_gram1239_run0 : Option (Grid 11) := box17503_11_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1239_run0_eq : (box17503_11_gram1237_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a98143814081903182a051a89384918484a14381a0818031)) = box17503_11_gram1239_run0 := by decide +kernel

private def box17503_11_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1239_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a981438140819031))).map Grid.toRows)
private def box17503_11_gram1239_run8 : Option (Grid 11) := box17503_11_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1239_run8_eq : (box17503_11_gram1239_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a981438140819031)) = box17503_11_gram1239_run8 := by decide +kernel

private def box17503_11_gram1239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1239_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980))).map Grid.toRows)
private def box17503_11_gram1239_run16 : Option (Grid 11) := box17503_11_gram1239_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1239_run16_eq : (box17503_11_gram1239_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980)) = box17503_11_gram1239_run16 := by decide +kernel

private def box17503_11_gram1239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1239_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941))).map Grid.toRows)
private def box17503_11_gram1239_run24 : Option (Grid 11) := box17503_11_gram1239_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1239_run24_eq : (box17503_11_gram1239_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17296a94391a292a19381a941)) = box17503_11_gram1239_run24 := by decide +kernel

private def box17503_11_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1239_run24.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_11_gram1239_run32 : Option (Grid 11) := box17503_11_gram1239_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1239_run32_eq : (box17503_11_gram1239_run24.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_11_gram1239_run32 := by decide +kernel

private theorem box17503_11_gram1239_run : box17503_11_gram1237_right.bind (run row17503Orientation.signs 37 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a98143814081903182a051a89384918484a14381a0818031) = box17503_11_gram1239_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a98143814081903182a051a89384918484a14381a0818031 box17503_11_gram1239_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a981438140819031 box17503_11_gram1239_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980 box17503_11_gram1239_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976297a192a17296a94391a292a19381a941 box17503_11_gram1239_run24_eq (box17503_11_gram1239_run32_eq))))

def box17503_11_gram1239 : Tree 11 := .close 37 0x21a7219772969276976297a192a17296a94391a292a19381a941a321321091a2725121a0a28582a0a980a285908475a190a1a98143814081903182a051a89384918484a14381a0818031
private theorem box17503_11_gram1239_checked : box17503_11_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1237_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1239_run (by decide +kernel)

def box17503_11_gram1237 : Tree 11 := .split 6 0x87a582a575a1a25191a851a8 1 8 (163049309957412) box17503_11_gram1238 box17503_11_gram1239
private theorem box17503_11_gram1237_checked : box17503_11_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1236_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1237_run box17503_11_gram1237_left_eq box17503_11_gram1237_right_eq box17503_11_gram1238_checked box17503_11_gram1239_checked

private def box17503_11_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1236_right.bind (run row17503Orientation.signs 8 0x74a1745187a5918375a154a1a25151a8))).map Grid.toRows)
private def box17503_11_gram1240_run0 : Option (Grid 11) := box17503_11_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1240_run0_eq : (box17503_11_gram1236_right.bind (run row17503Orientation.signs 8 0x74a1745187a5918375a154a1a25151a8)) = box17503_11_gram1240_run0 := by decide +kernel

private theorem box17503_11_gram1240_run : box17503_11_gram1236_right.bind (run row17503Orientation.signs 8 0x74a1745187a5918375a154a1a25151a8) = box17503_11_gram1240_run0 :=
  box17503_11_gram1240_run0_eq

private def box17503_11_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1240_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1240_left : Option (Grid 11) := box17503_11_gram1240_leftRows.map Grid.ofRows
private theorem box17503_11_gram1240_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1240_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1240_left := by decide +kernel

private def box17503_11_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1240_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1240_right : Option (Grid 11) := box17503_11_gram1240_rightRows.map Grid.ofRows
private theorem box17503_11_gram1240_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1240_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1240_right := by decide +kernel

private def box17503_11_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1240_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1241_run0 : Option (Grid 11) := box17503_11_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1241_run0_eq : (box17503_11_gram1240_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_11_gram1241_run0 := by decide +kernel

private def box17503_11_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1241_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8))).map Grid.toRows)
private def box17503_11_gram1241_run8 : Option (Grid 11) := box17503_11_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1241_run8_eq : (box17503_11_gram1241_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8)) = box17503_11_gram1241_run8 := by decide +kernel

private def box17503_11_gram1241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1241_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a98197819381))).map Grid.toRows)
private def box17503_11_gram1241_run16 : Option (Grid 11) := box17503_11_gram1241_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1241_run16_eq : (box17503_11_gram1241_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a98197819381)) = box17503_11_gram1241_run16 := by decide +kernel

private def box17503_11_gram1241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1241_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_11_gram1241_run24 : Option (Grid 11) := box17503_11_gram1241_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1241_run24_eq : (box17503_11_gram1241_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_11_gram1241_run24 := by decide +kernel

private theorem box17503_11_gram1241_run : box17503_11_gram1240_left.bind (run row17503Orientation.signs 29 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a89184918387a184a1a3819381a0818031) = box17503_11_gram1241_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a89184918387a184a1a3819381a0818031 box17503_11_gram1241_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8 box17503_11_gram1241_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a2859285954397a154a1a98197819381 box17503_11_gram1241_run16_eq (box17503_11_gram1241_run24_eq)))

def box17503_11_gram1241 : Tree 11 := .close 29 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_11_gram1241_checked : box17503_11_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1240_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1241_run (by decide +kernel)

private def box17503_11_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1240_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1242_run0 : Option (Grid 11) := box17503_11_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run0_eq : (box17503_11_gram1240_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_11_gram1242_run0 := by decide +kernel

private def box17503_11_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1242_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_11_gram1242_run8 : Option (Grid 11) := box17503_11_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run8_eq : (box17503_11_gram1242_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a8)) = box17503_11_gram1242_run8 := by decide +kernel

private def box17503_11_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1242_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1))).map Grid.toRows)
private def box17503_11_gram1242_run16 : Option (Grid 11) := box17503_11_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run16_eq : (box17503_11_gram1242_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1)) = box17503_11_gram1242_run16 := by decide +kernel

private def box17503_11_gram1242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1242_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296))).map Grid.toRows)
private def box17503_11_gram1242_run24 : Option (Grid 11) := box17503_11_gram1242_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run24_eq : (box17503_11_gram1242_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296)) = box17503_11_gram1242_run24 := by decide +kernel

private def box17503_11_gram1242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1242_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276))).map Grid.toRows)
private def box17503_11_gram1242_run32 : Option (Grid 11) := box17503_11_gram1242_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run32_eq : (box17503_11_gram1242_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a971a041a980a94040989276)) = box17503_11_gram1242_run32 := by decide +kernel

private def box17503_11_gram1242_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1242_run32.bind (run row17503Orientation.signs 2 0xa0929052))).map Grid.toRows)
private def box17503_11_gram1242_run40 : Option (Grid 11) := box17503_11_gram1242_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1242_run40_eq : (box17503_11_gram1242_run32.bind (run row17503Orientation.signs 2 0xa0929052)) = box17503_11_gram1242_run40 := by decide +kernel

private theorem box17503_11_gram1242_run : box17503_11_gram1240_right.bind (run row17503Orientation.signs 42 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_11_gram1242_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031 box17503_11_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a8 box17503_11_gram1242_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1 box17503_11_gram1242_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296 box17503_11_gram1242_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa092905292a190a1a971a041a980a94040989276 box17503_11_gram1242_run32_eq (box17503_11_gram1242_run40_eq)))))

def box17503_11_gram1242 : Tree 11 := .close 42 0xa092905292a190a1a971a041a980a94040989276a28591a297629052725182a021a07296a285928582a0a2859084954375a154a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_11_gram1242_checked : box17503_11_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1240_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1242_run (by decide +kernel)

def box17503_11_gram1240 : Tree 11 := .split 8 0x74a1745187a5918375a154a1a25151a8 1 8 (163049309957412) box17503_11_gram1241 box17503_11_gram1242
private theorem box17503_11_gram1240_checked : box17503_11_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1236_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1240_run box17503_11_gram1240_left_eq box17503_11_gram1240_right_eq box17503_11_gram1241_checked box17503_11_gram1242_checked

def box17503_11_gram1236 : Tree 11 := .split 2 0xa083a381 8 10 (-87089276379344) box17503_11_gram1237 box17503_11_gram1240
private theorem box17503_11_gram1236_checked : box17503_11_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1235_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1236_run box17503_11_gram1236_left_eq box17503_11_gram1236_right_eq box17503_11_gram1237_checked box17503_11_gram1240_checked

private def box17503_11_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1235_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_11_gram1243_run0 : Option (Grid 11) := box17503_11_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1243_run0_eq : (box17503_11_gram1235_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1243_run0 := by decide +kernel

private theorem box17503_11_gram1243_run : box17503_11_gram1235_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1243_run0 :=
  box17503_11_gram1243_run0_eq

private def box17503_11_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1243_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1243_left : Option (Grid 11) := box17503_11_gram1243_leftRows.map Grid.ofRows
private theorem box17503_11_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1243_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1243_left := by decide +kernel

private def box17503_11_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1243_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1243_right : Option (Grid 11) := box17503_11_gram1243_rightRows.map Grid.ofRows
private theorem box17503_11_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1243_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1243_right := by decide +kernel

private def box17503_11_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1243_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381))).map Grid.toRows)
private def box17503_11_gram1244_run0 : Option (Grid 11) := box17503_11_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1244_run0_eq : (box17503_11_gram1243_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381)) = box17503_11_gram1244_run0 := by decide +kernel

private theorem box17503_11_gram1244_run : box17503_11_gram1243_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381) = box17503_11_gram1244_run0 :=
  box17503_11_gram1244_run0_eq

private def box17503_11_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1244_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1244_left : Option (Grid 11) := box17503_11_gram1244_leftRows.map Grid.ofRows
private theorem box17503_11_gram1244_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1244_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1244_left := by decide +kernel

private def box17503_11_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1244_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1244_right : Option (Grid 11) := box17503_11_gram1244_rightRows.map Grid.ofRows
private theorem box17503_11_gram1244_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1244_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1244_right := by decide +kernel

private def box17503_11_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1244_left.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1245_run0 : Option (Grid 11) := box17503_11_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1245_run0_eq : (box17503_11_gram1244_left.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031)) = box17503_11_gram1245_run0 := by decide +kernel

private def box17503_11_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1245_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184))).map Grid.toRows)
private def box17503_11_gram1245_run8 : Option (Grid 11) := box17503_11_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1245_run8_eq : (box17503_11_gram1245_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184)) = box17503_11_gram1245_run8 := by decide +kernel

private def box17503_11_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1245_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a9439543))).map Grid.toRows)
private def box17503_11_gram1245_run16 : Option (Grid 11) := box17503_11_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1245_run16_eq : (box17503_11_gram1245_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a9439543)) = box17503_11_gram1245_run16 := by decide +kernel

private def box17503_11_gram1245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1245_run16.bind (run row17503Orientation.signs 2 0x409890a2))).map Grid.toRows)
private def box17503_11_gram1245_run24 : Option (Grid 11) := box17503_11_gram1245_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1245_run24_eq : (box17503_11_gram1245_run16.bind (run row17503Orientation.signs 2 0x409890a2)) = box17503_11_gram1245_run24 := by decide +kernel

private theorem box17503_11_gram1245_run : box17503_11_gram1244_left.bind (run row17503Orientation.signs 26 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031) = box17503_11_gram1245_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031 box17503_11_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184 box17503_11_gram1245_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x409890a2905292a121a0a28582a0a285a9439543 box17503_11_gram1245_run16_eq (box17503_11_gram1245_run24_eq)))

def box17503_11_gram1245 : Tree 11 := .close 26 0x409890a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031
private theorem box17503_11_gram1245_checked : box17503_11_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1244_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1245_run (by decide +kernel)

private def box17503_11_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1244_right.bind (run row17503Orientation.signs 8 0xa28582a0a2519381438191a851a884a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1246_run0 : Option (Grid 11) := box17503_11_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1246_run0_eq : (box17503_11_gram1244_right.bind (run row17503Orientation.signs 8 0xa28582a0a2519381438191a851a884a1a981a0818031)) = box17503_11_gram1246_run0 := by decide +kernel

private def box17503_11_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1246_run0.bind (run row17503Orientation.signs 3 0xa28582a0a251))).map Grid.toRows)
private def box17503_11_gram1246_run8 : Option (Grid 11) := box17503_11_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1246_run8_eq : (box17503_11_gram1246_run0.bind (run row17503Orientation.signs 3 0xa28582a0a251)) = box17503_11_gram1246_run8 := by decide +kernel

private theorem box17503_11_gram1246_run : box17503_11_gram1244_right.bind (run row17503Orientation.signs 11 0xa28582a0a2519381438191a851a884a1a981a0818031) = box17503_11_gram1246_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a2519381438191a851a884a1a981a0818031 box17503_11_gram1246_run0_eq (box17503_11_gram1246_run8_eq)

private def box17503_11_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1246_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1246_left : Option (Grid 11) := box17503_11_gram1246_leftRows.map Grid.ofRows
private theorem box17503_11_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1246_run8 0 0 1 10 (118280064807941) false = box17503_11_gram1246_left := by decide +kernel

private def box17503_11_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1246_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1246_right : Option (Grid 11) := box17503_11_gram1246_rightRows.map Grid.ofRows
private theorem box17503_11_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1246_run8 0 0 1 10 (118280064807941) true = box17503_11_gram1246_right := by decide +kernel

private def box17503_11_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1246_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a193814381725182a021a051a89184a94375a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram1247_run0 : Option (Grid 11) := box17503_11_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1247_run0_eq : (box17503_11_gram1246_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a193814381725182a021a051a89184a94375a184a1a381a081)) = box17503_11_gram1247_run0 := by decide +kernel

private def box17503_11_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1247_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a193814381725182a0))).map Grid.toRows)
private def box17503_11_gram1247_run8 : Option (Grid 11) := box17503_11_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1247_run8_eq : (box17503_11_gram1247_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285a94397a193814381725182a0)) = box17503_11_gram1247_run8 := by decide +kernel

private def box17503_11_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1247_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_11_gram1247_run16 : Option (Grid 11) := box17503_11_gram1247_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1247_run16_eq : (box17503_11_gram1247_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_11_gram1247_run16 := by decide +kernel

private theorem box17503_11_gram1247_run : box17503_11_gram1246_left.bind (run row17503Orientation.signs 20 0x312032a921a993a89276a285a94397a193814381725182a021a051a89184a94375a184a1a381a081) = box17503_11_gram1247_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a89276a285a94397a193814381725182a021a051a89184a94375a184a1a381a081 box17503_11_gram1247_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a89276a285a94397a193814381725182a0 box17503_11_gram1247_run8_eq (box17503_11_gram1247_run16_eq))

def box17503_11_gram1247 : Tree 11 := .close 20 0x312032a921a993a89276a285a94397a193814381725182a021a051a89184a94375a184a1a381a081
private theorem box17503_11_gram1247_checked : box17503_11_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1246_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1247_run (by decide +kernel)

private def box17503_11_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1246_right.bind (run row17503Orientation.signs 8 0x93a8a9439381438182a091a891a487a375a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram1248_run0 : Option (Grid 11) := box17503_11_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1248_run0_eq : (box17503_11_gram1246_right.bind (run row17503Orientation.signs 8 0x93a8a9439381438182a091a891a487a375a184a1a381a081)) = box17503_11_gram1248_run0 := by decide +kernel

private def box17503_11_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1248_run0.bind (run row17503Orientation.signs 4 0x93a8a94393814381))).map Grid.toRows)
private def box17503_11_gram1248_run8 : Option (Grid 11) := box17503_11_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1248_run8_eq : (box17503_11_gram1248_run0.bind (run row17503Orientation.signs 4 0x93a8a94393814381)) = box17503_11_gram1248_run8 := by decide +kernel

private theorem box17503_11_gram1248_run : box17503_11_gram1246_right.bind (run row17503Orientation.signs 12 0x93a8a9439381438182a091a891a487a375a184a1a381a081) = box17503_11_gram1248_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a9439381438182a091a891a487a375a184a1a381a081 box17503_11_gram1248_run0_eq (box17503_11_gram1248_run8_eq)

private def box17503_11_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1248_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1248_left : Option (Grid 11) := box17503_11_gram1248_leftRows.map Grid.ofRows
private theorem box17503_11_gram1248_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1248_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1248_left := by decide +kernel

private def box17503_11_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1248_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1248_right : Option (Grid 11) := box17503_11_gram1248_rightRows.map Grid.ofRows
private theorem box17503_11_gram1248_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1248_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1248_right := by decide +kernel

private def box17503_11_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1248_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381a251725121a093a851a8a2859184718387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram1249_run0 : Option (Grid 11) := box17503_11_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1249_run0_eq : (box17503_11_gram1248_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381a251725121a093a851a8a2859184718387a184a1a381a081)) = box17503_11_gram1249_run0 := by decide +kernel

private def box17503_11_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381a251725121a093a8))).map Grid.toRows)
private def box17503_11_gram1249_run8 : Option (Grid 11) := box17503_11_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1249_run8_eq : (box17503_11_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381a251725121a093a8)) = box17503_11_gram1249_run8 := by decide +kernel

private def box17503_11_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1249_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_11_gram1249_run16 : Option (Grid 11) := box17503_11_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1249_run16_eq : (box17503_11_gram1249_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_11_gram1249_run16 := by decide +kernel

private theorem box17503_11_gram1249_run : box17503_11_gram1248_left.bind (run row17503Orientation.signs 20 0x312032a921a993a89276a94397a14381a251725121a093a851a8a2859184718387a184a1a381a081) = box17503_11_gram1249_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a89276a94397a14381a251725121a093a851a8a2859184718387a184a1a381a081 box17503_11_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a89276a94397a14381a251725121a093a8 box17503_11_gram1249_run8_eq (box17503_11_gram1249_run16_eq))

def box17503_11_gram1249 : Tree 11 := .close 20 0x312032a921a993a89276a94397a14381a251725121a093a851a8a2859184718387a184a1a381a081
private theorem box17503_11_gram1249_checked : box17503_11_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1248_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1249_run (by decide +kernel)

private def box17503_11_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1248_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a851a8a285918487a3a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1250_run0 : Option (Grid 11) := box17503_11_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1250_run0_eq : (box17503_11_gram1248_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a851a8a285918487a3a94387a184a1a381a08182a0)) = box17503_11_gram1250_run0 := by decide +kernel

private def box17503_11_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1250_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a851a8a285))).map Grid.toRows)
private def box17503_11_gram1250_run8 : Option (Grid 11) := box17503_11_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1250_run8_eq : (box17503_11_gram1250_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a851a8a285)) = box17503_11_gram1250_run8 := by decide +kernel

private theorem box17503_11_gram1250_run : box17503_11_gram1248_right.bind (run row17503Orientation.signs 16 0x927692a1a251725121a097a851a8a285918487a3a94387a184a1a381a08182a0) = box17503_11_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a1a251725121a097a851a8a285918487a3a94387a184a1a381a08182a0 box17503_11_gram1250_run0_eq (box17503_11_gram1250_run8_eq)

def box17503_11_gram1250 : Tree 11 := .close 16 0x927692a1a251725121a097a851a8a285918487a3a94387a184a1a381a08182a0
private theorem box17503_11_gram1250_checked : box17503_11_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1248_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1250_run (by decide +kernel)

def box17503_11_gram1248 : Tree 11 := .split 12 0x93a8a9439381438182a091a891a487a375a184a1a381a081 8 10 (-93327434065064) box17503_11_gram1249 box17503_11_gram1250
private theorem box17503_11_gram1248_checked : box17503_11_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1248_run box17503_11_gram1248_left_eq box17503_11_gram1248_right_eq box17503_11_gram1249_checked box17503_11_gram1250_checked

def box17503_11_gram1246 : Tree 11 := .split 11 0xa28582a0a2519381438191a851a884a1a981a0818031 1 10 (118280064807941) box17503_11_gram1247 box17503_11_gram1248
private theorem box17503_11_gram1246_checked : box17503_11_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1244_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1246_run box17503_11_gram1246_left_eq box17503_11_gram1246_right_eq box17503_11_gram1247_checked box17503_11_gram1248_checked

def box17503_11_gram1244 : Tree 11 := .split 7 0x90319381a251a03191a851a8a381 1 8 (163049309957412) box17503_11_gram1245 box17503_11_gram1246
private theorem box17503_11_gram1244_checked : box17503_11_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1243_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1244_run box17503_11_gram1244_left_eq box17503_11_gram1244_right_eq box17503_11_gram1245_checked box17503_11_gram1246_checked

private def box17503_11_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1243_right.bind (run row17503Orientation.signs 4 0xa25191a851a884a1))).map Grid.toRows)
private def box17503_11_gram1251_run0 : Option (Grid 11) := box17503_11_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1251_run0_eq : (box17503_11_gram1243_right.bind (run row17503Orientation.signs 4 0xa25191a851a884a1)) = box17503_11_gram1251_run0 := by decide +kernel

private theorem box17503_11_gram1251_run : box17503_11_gram1243_right.bind (run row17503Orientation.signs 4 0xa25191a851a884a1) = box17503_11_gram1251_run0 :=
  box17503_11_gram1251_run0_eq

private def box17503_11_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1251_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1251_left : Option (Grid 11) := box17503_11_gram1251_leftRows.map Grid.ofRows
private theorem box17503_11_gram1251_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1251_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1251_left := by decide +kernel

private def box17503_11_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1251_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1251_right : Option (Grid 11) := box17503_11_gram1251_rightRows.map Grid.ofRows
private theorem box17503_11_gram1251_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1251_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1251_right := by decide +kernel

private def box17503_11_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1251_left.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1252_run0 : Option (Grid 11) := box17503_11_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1252_run0_eq : (box17503_11_gram1251_left.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384918487a384a140a1a3814381a0818031)) = box17503_11_gram1252_run0 := by decide +kernel

private def box17503_11_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1252_run0.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384))).map Grid.toRows)
private def box17503_11_gram1252_run8 : Option (Grid 11) := box17503_11_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1252_run8_eq : (box17503_11_gram1252_run0.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384)) = box17503_11_gram1252_run8 := by decide +kernel

private def box17503_11_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1252_run8.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081))).map Grid.toRows)
private def box17503_11_gram1252_run16 : Option (Grid 11) := box17503_11_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1252_run16_eq : (box17503_11_gram1252_run8.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081)) = box17503_11_gram1252_run16 := by decide +kernel

private def box17503_11_gram1252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1252_run16.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a285))).map Grid.toRows)
private def box17503_11_gram1252_run24 : Option (Grid 11) := box17503_11_gram1252_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1252_run24_eq : (box17503_11_gram1252_run16.bind (run row17503Orientation.signs 8 0x9276928597a4a920a285905292a1725182a021a0a285)) = box17503_11_gram1252_run24 := by decide +kernel

private def box17503_11_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1252_run24.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_11_gram1252_run32 : Option (Grid 11) := box17503_11_gram1252_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1252_run32_eq : (box17503_11_gram1252_run24.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_11_gram1252_run32 := by decide +kernel

private theorem box17503_11_gram1252_run : box17503_11_gram1251_left.bind (run row17503Orientation.signs 35 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384918487a384a140a1a3814381a0818031) = box17503_11_gram1252_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384918487a384a140a1a3814381a0818031 box17503_11_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384 box17503_11_gram1252_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081 box17503_11_gram1252_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a4a920a285905292a1725182a021a0a285 box17503_11_gram1252_run24_eq (box17503_11_gram1252_run32_eq))))

def box17503_11_gram1252 : Tree 11 := .close 35 0x9276928597a4a920a285905292a1725182a021a0a2859084954375a174a154a1a98193814081903182a0743053a851a870a850a89384918487a384a140a1a3814381a0818031
private theorem box17503_11_gram1252_checked : box17503_11_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1251_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1252_run (by decide +kernel)

private def box17503_11_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1251_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a2859381438182a053a891a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1253_run0 : Option (Grid 11) := box17503_11_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1253_run0_eq : (box17503_11_gram1251_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a2859381438182a053a891a851a8918484a1a381a0818031)) = box17503_11_gram1253_run0 := by decide +kernel

private def box17503_11_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1253_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a2859381438182a0))).map Grid.toRows)
private def box17503_11_gram1253_run8 : Option (Grid 11) := box17503_11_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1253_run8_eq : (box17503_11_gram1253_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a2859381438182a0)) = box17503_11_gram1253_run8 := by decide +kernel

private theorem box17503_11_gram1253_run : box17503_11_gram1251_right.bind (run row17503Orientation.signs 15 0x82a0a28582a0a2859381438182a053a891a851a8918484a1a381a0818031) = box17503_11_gram1253_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a0a28582a0a2859381438182a053a891a851a8918484a1a381a0818031 box17503_11_gram1253_run0_eq (box17503_11_gram1253_run8_eq)

private def box17503_11_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1253_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1253_left : Option (Grid 11) := box17503_11_gram1253_leftRows.map Grid.ofRows
private theorem box17503_11_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1253_run8 0 0 1 10 (118280064807941) false = box17503_11_gram1253_left := by decide +kernel

private def box17503_11_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1253_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1253_right : Option (Grid 11) := box17503_11_gram1253_rightRows.map Grid.ofRows
private theorem box17503_11_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1253_run8 0 0 1 10 (118280064807941) true = box17503_11_gram1253_right := by decide +kernel

private def box17503_11_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1253_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a09184a94375a184a1a941))).map Grid.toRows)
private def box17503_11_gram1254_run0 : Option (Grid 11) := box17503_11_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1254_run0_eq : (box17503_11_gram1253_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a09184a94375a184a1a941)) = box17503_11_gram1254_run0 := by decide +kernel

private def box17503_11_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1254_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram1254_run8 : Option (Grid 11) := box17503_11_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1254_run8_eq : (box17503_11_gram1254_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram1254_run8 := by decide +kernel

private theorem box17503_11_gram1254_run : box17503_11_gram1253_left.bind (run row17503Orientation.signs 10 0x927697a192a1725121a09184a94375a184a1a941) = box17503_11_gram1254_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a1725121a09184a94375a184a1a941 box17503_11_gram1254_run0_eq (box17503_11_gram1254_run8_eq)

def box17503_11_gram1254 : Tree 11 := .close 10 0x927697a192a1725121a09184a94375a184a1a941
private theorem box17503_11_gram1254_checked : box17503_11_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1253_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1254_run (by decide +kernel)

private def box17503_11_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1253_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184a943954375a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1255_run0 : Option (Grid 11) := box17503_11_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1255_run0_eq : (box17503_11_gram1253_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184a943954375a184a154a1a381a081a941)) = box17503_11_gram1255_run0 := by decide +kernel

private def box17503_11_gram1255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1255_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184))).map Grid.toRows)
private def box17503_11_gram1255_run8 : Option (Grid 11) := box17503_11_gram1255_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1255_run8_eq : (box17503_11_gram1255_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184)) = box17503_11_gram1255_run8 := by decide +kernel

private def box17503_11_gram1255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1255_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976297a1))).map Grid.toRows)
private def box17503_11_gram1255_run16 : Option (Grid 11) := box17503_11_gram1255_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1255_run16_eq : (box17503_11_gram1255_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976297a1)) = box17503_11_gram1255_run16 := by decide +kernel

private theorem box17503_11_gram1255_run : box17503_11_gram1253_right.bind (run row17503Orientation.signs 23 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184a943954375a184a154a1a381a081a941) = box17503_11_gram1255_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184a943954375a184a154a1a381a081a941 box17503_11_gram1255_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184 box17503_11_gram1255_run8_eq (box17503_11_gram1255_run16_eq))

def box17503_11_gram1255 : Tree 11 := .close 23 0x21a7219772969276a285976297a192a1725121a091a851a8729692859184a943954375a184a154a1a381a081a941
private theorem box17503_11_gram1255_checked : box17503_11_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1253_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1255_run (by decide +kernel)

def box17503_11_gram1253 : Tree 11 := .split 15 0x82a0a28582a0a2859381438182a053a891a851a8918484a1a381a0818031 1 10 (118280064807941) box17503_11_gram1254 box17503_11_gram1255
private theorem box17503_11_gram1253_checked : box17503_11_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1251_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1253_run box17503_11_gram1253_left_eq box17503_11_gram1253_right_eq box17503_11_gram1254_checked box17503_11_gram1255_checked

def box17503_11_gram1251 : Tree 11 := .split 4 0xa25191a851a884a1 1 8 (163049309957412) box17503_11_gram1252 box17503_11_gram1253
private theorem box17503_11_gram1251_checked : box17503_11_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1243_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1251_run box17503_11_gram1251_left_eq box17503_11_gram1251_right_eq box17503_11_gram1252_checked box17503_11_gram1253_checked

def box17503_11_gram1243 : Tree 11 := .split 2 0x91a451a4 8 10 (-87089276379344) box17503_11_gram1244 box17503_11_gram1251
private theorem box17503_11_gram1243_checked : box17503_11_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1235_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1243_run box17503_11_gram1243_left_eq box17503_11_gram1243_right_eq box17503_11_gram1244_checked box17503_11_gram1251_checked

def box17503_11_gram1235 : Tree 11 := .split 0 0x0 1 10 (112041907122222) box17503_11_gram1236 box17503_11_gram1243
theorem box17503_11_gram1235_checked : box17503_11_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1235_run box17503_11_gram1235_left_eq box17503_11_gram1235_right_eq box17503_11_gram1236_checked box17503_11_gram1243_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

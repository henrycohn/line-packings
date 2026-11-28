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
private theorem box17503_11_gram1894_run : box17503_11_gram1893_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1893_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1893_left

private def box17503_11_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1893_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1894_left : Option (Grid 11) := box17503_11_gram1894_leftRows.map Grid.ofRows
private theorem box17503_11_gram1894_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1893_left 0 0 1 8 (126722505192529) false = box17503_11_gram1894_left := by decide +kernel

private def box17503_11_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1893_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1894_right : Option (Grid 11) := box17503_11_gram1894_rightRows.map Grid.ofRows
private theorem box17503_11_gram1894_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1893_left 0 0 1 8 (126722505192529) true = box17503_11_gram1894_right := by decide +kernel

private def box17503_11_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1894_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a0818031))).map Grid.toRows)
private def box17503_11_gram1895_run0 : Option (Grid 11) := box17503_11_gram1895_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1895_run0_eq : (box17503_11_gram1894_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a0818031)) = box17503_11_gram1895_run0 := by decide +kernel

private def box17503_11_gram1895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1895_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1895_run8 : Option (Grid 11) := box17503_11_gram1895_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1895_run8_eq : (box17503_11_gram1895_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1895_run8 := by decide +kernel

private theorem box17503_11_gram1895_run : box17503_11_gram1894_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a0818031) = box17503_11_gram1895_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a0818031 box17503_11_gram1895_run0_eq (box17503_11_gram1895_run8_eq)

private def box17503_11_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1895_run8 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1895_left : Option (Grid 11) := box17503_11_gram1895_leftRows.map Grid.ofRows
private theorem box17503_11_gram1895_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1895_run8 0 0 1 10 (186899799350856) false = box17503_11_gram1895_left := by decide +kernel

private def box17503_11_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1895_run8 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1895_right : Option (Grid 11) := box17503_11_gram1895_rightRows.map Grid.ofRows
private theorem box17503_11_gram1895_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1895_run8 0 0 1 10 (186899799350856) true = box17503_11_gram1895_right := by decide +kernel

private def box17503_11_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1895_left.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0a310431050a850a4918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1896_run0 : Option (Grid 11) := box17503_11_gram1896_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1896_run0_eq : (box17503_11_gram1895_left.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0a310431050a850a4918484a140a1a081)) = box17503_11_gram1896_run0 := by decide +kernel

private def box17503_11_gram1896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1896_run0.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0))).map Grid.toRows)
private def box17503_11_gram1896_run8 : Option (Grid 11) := box17503_11_gram1896_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1896_run8_eq : (box17503_11_gram1896_run0.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0)) = box17503_11_gram1896_run8 := by decide +kernel

private def box17503_11_gram1896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1896_run8.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a285))).map Grid.toRows)
private def box17503_11_gram1896_run16 : Option (Grid 11) := box17503_11_gram1896_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1896_run16_eq : (box17503_11_gram1896_run8.bind (run row17503Orientation.signs 8 0x9243324042989285938142a095803280a285)) = box17503_11_gram1896_run16 := by decide +kernel

private def box17503_11_gram1896_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1896_run16.bind (run row17503Orientation.signs 1 0x9243))).map Grid.toRows)
private def box17503_11_gram1896_run24 : Option (Grid 11) := box17503_11_gram1896_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1896_run24_eq : (box17503_11_gram1896_run16.bind (run row17503Orientation.signs 1 0x9243)) = box17503_11_gram1896_run24 := by decide +kernel

private theorem box17503_11_gram1896_run : box17503_11_gram1895_left.bind (run row17503Orientation.signs 25 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0a310431050a850a4918484a140a1a081) = box17503_11_gram1896_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0a310431050a850a4918484a140a1a081 box17503_11_gram1896_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0 box17503_11_gram1896_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9243324042989285938142a095803280a285 box17503_11_gram1896_run16_eq (box17503_11_gram1896_run24_eq)))

private def box17503_11_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1896_run24 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1896_left : Option (Grid 11) := box17503_11_gram1896_leftRows.map Grid.ofRows
private theorem box17503_11_gram1896_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1896_run24 0 0 8 10 (-37184014893588) false = box17503_11_gram1896_left := by decide +kernel

private def box17503_11_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1896_run24 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1896_right : Option (Grid 11) := box17503_11_gram1896_rightRows.map Grid.ofRows
private theorem box17503_11_gram1896_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1896_run24 0 0 8 10 (-37184014893588) true = box17503_11_gram1896_right := by decide +kernel

private def box17503_11_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1896_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8))).map Grid.toRows)
private def box17503_11_gram1897_run0 : Option (Grid 11) := box17503_11_gram1897_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1897_run0_eq : (box17503_11_gram1896_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8)) = box17503_11_gram1897_run0 := by decide +kernel

private theorem box17503_11_gram1897_run : box17503_11_gram1896_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8) = box17503_11_gram1897_run0 :=
  box17503_11_gram1897_run0_eq

def box17503_11_gram1897 : Tree 11 := .close 8 0x809490529285954354a153a851a850a8
private theorem box17503_11_gram1897_checked : box17503_11_gram1897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1896_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1897_run (by decide +kernel)

private def box17503_11_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1896_right.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a021a095803240431050a84298a2859184958240a14381a08184a082a0))).map Grid.toRows)
private def box17503_11_gram1898_run0 : Option (Grid 11) := box17503_11_gram1898_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1898_run0_eq : (box17503_11_gram1896_right.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a021a095803240431050a84298a2859184958240a14381a08184a082a0)) = box17503_11_gram1898_run0 := by decide +kernel

private def box17503_11_gram1898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1898_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a021a095803240431050a84298))).map Grid.toRows)
private def box17503_11_gram1898_run8 : Option (Grid 11) := box17503_11_gram1898_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1898_run8_eq : (box17503_11_gram1898_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a021a095803240431050a84298)) = box17503_11_gram1898_run8 := by decide +kernel

private def box17503_11_gram1898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1898_run8.bind (run row17503Orientation.signs 5 0x84308410431040989052))).map Grid.toRows)
private def box17503_11_gram1898_run16 : Option (Grid 11) := box17503_11_gram1898_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1898_run16_eq : (box17503_11_gram1898_run8.bind (run row17503Orientation.signs 5 0x84308410431040989052)) = box17503_11_gram1898_run16 := by decide +kernel

private theorem box17503_11_gram1898_run : box17503_11_gram1896_right.bind (run row17503Orientation.signs 21 0x84308410431040989052923184a021a095803240431050a84298a2859184958240a14381a08184a082a0) = box17503_11_gram1898_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84308410431040989052923184a021a095803240431050a84298a2859184958240a14381a08184a082a0 box17503_11_gram1898_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84308410431040989052923184a021a095803240431050a84298 box17503_11_gram1898_run8_eq (box17503_11_gram1898_run16_eq))

def box17503_11_gram1898 : Tree 11 := .close 21 0x84308410431040989052923184a021a095803240431050a84298a2859184958240a14381a08184a082a0
private theorem box17503_11_gram1898_checked : box17503_11_gram1898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1896_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1898_run (by decide +kernel)

def box17503_11_gram1896 : Tree 11 := .split 25 0x9243324042989285938142a095803280a28551a4918443819081904184a054a082a0a310431050a850a4918484a140a1a081 8 10 (-37184014893588) box17503_11_gram1897 box17503_11_gram1898
private theorem box17503_11_gram1896_checked : box17503_11_gram1896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1895_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1896_run box17503_11_gram1896_left_eq box17503_11_gram1896_right_eq box17503_11_gram1897_checked box17503_11_gram1898_checked

private def box17503_11_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1895_right.bind (run row17503Orientation.signs 8 0x904154a0a310431053a850a850a440a1a041a310))).map Grid.toRows)
private def box17503_11_gram1899_run0 : Option (Grid 11) := box17503_11_gram1899_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1899_run0_eq : (box17503_11_gram1895_right.bind (run row17503Orientation.signs 8 0x904154a0a310431053a850a850a440a1a041a310)) = box17503_11_gram1899_run0 := by decide +kernel

private def box17503_11_gram1899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1899_run0.bind (run row17503Orientation.signs 2 0x904154a0))).map Grid.toRows)
private def box17503_11_gram1899_run8 : Option (Grid 11) := box17503_11_gram1899_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1899_run8_eq : (box17503_11_gram1899_run0.bind (run row17503Orientation.signs 2 0x904154a0)) = box17503_11_gram1899_run8 := by decide +kernel

private theorem box17503_11_gram1899_run : box17503_11_gram1895_right.bind (run row17503Orientation.signs 10 0x904154a0a310431053a850a850a440a1a041a310) = box17503_11_gram1899_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904154a0a310431053a850a850a440a1a041a310 box17503_11_gram1899_run0_eq (box17503_11_gram1899_run8_eq)

private def box17503_11_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1899_run8 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1899_left : Option (Grid 11) := box17503_11_gram1899_leftRows.map Grid.ofRows
private theorem box17503_11_gram1899_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1899_run8 0 0 8 10 (-37184014893588) false = box17503_11_gram1899_left := by decide +kernel

private def box17503_11_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1899_run8 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1899_right : Option (Grid 11) := box17503_11_gram1899_rightRows.map Grid.ofRows
private theorem box17503_11_gram1899_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1899_run8 0 0 8 10 (-37184014893588) true = box17503_11_gram1899_right := by decide +kernel

private theorem box17503_11_gram1900_run : box17503_11_gram1899_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1899_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1899_left

private def box17503_11_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1899_left 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1900_left : Option (Grid 11) := box17503_11_gram1900_leftRows.map Grid.ofRows
private theorem box17503_11_gram1900_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1899_left 0 0 1 8 (114613570270901) false = box17503_11_gram1900_left := by decide +kernel

private def box17503_11_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1899_left 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1900_right : Option (Grid 11) := box17503_11_gram1900_rightRows.map Grid.ofRows
private theorem box17503_11_gram1900_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1899_left 0 0 1 8 (114613570270901) true = box17503_11_gram1900_right := by decide +kernel

private def box17503_11_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1900_left.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1901_run0 : Option (Grid 11) := box17503_11_gram1901_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1901_run0_eq : (box17503_11_gram1900_left.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031)) = box17503_11_gram1901_run0 := by decide +kernel

private def box17503_11_gram1901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1901_run0.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_11_gram1901_run8 : Option (Grid 11) := box17503_11_gram1901_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1901_run8_eq : (box17503_11_gram1901_run0.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0)) = box17503_11_gram1901_run8 := by decide +kernel

private def box17503_11_gram1901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1901_run8.bind (run row17503Orientation.signs 1 0xa298))).map Grid.toRows)
private def box17503_11_gram1901_run16 : Option (Grid 11) := box17503_11_gram1901_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1901_run16_eq : (box17503_11_gram1901_run8.bind (run row17503Orientation.signs 1 0xa298)) = box17503_11_gram1901_run16 := by decide +kernel

private theorem box17503_11_gram1901_run : box17503_11_gram1900_left.bind (run row17503Orientation.signs 17 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031) = box17503_11_gram1901_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031 box17503_11_gram1901_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa298a285928595a3a943a9819381438182a0 box17503_11_gram1901_run8_eq (box17503_11_gram1901_run16_eq))

def box17503_11_gram1901 : Tree 11 := .close 17 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031
private theorem box17503_11_gram1901_checked : box17503_11_gram1901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1900_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1901_run (by decide +kernel)

private def box17503_11_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1900_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381438153a850a8918484a1))).map Grid.toRows)
private def box17503_11_gram1902_run0 : Option (Grid 11) := box17503_11_gram1902_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1902_run0_eq : (box17503_11_gram1900_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381438153a850a8918484a1)) = box17503_11_gram1902_run0 := by decide +kernel

private def box17503_11_gram1902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1902_run0.bind (run row17503Orientation.signs 6 0x8094905292a8a285928595a3))).map Grid.toRows)
private def box17503_11_gram1902_run8 : Option (Grid 11) := box17503_11_gram1902_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1902_run8_eq : (box17503_11_gram1902_run0.bind (run row17503Orientation.signs 6 0x8094905292a8a285928595a3)) = box17503_11_gram1902_run8 := by decide +kernel

private theorem box17503_11_gram1902_run : box17503_11_gram1900_right.bind (run row17503Orientation.signs 14 0x8094905292a8a285928595a3a943a9819381438153a850a8918484a1) = box17503_11_gram1902_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a8a285928595a3a943a9819381438153a850a8918484a1 box17503_11_gram1902_run0_eq (box17503_11_gram1902_run8_eq)

def box17503_11_gram1902 : Tree 11 := .close 14 0x8094905292a8a285928595a3a943a9819381438153a850a8918484a1
private theorem box17503_11_gram1902_checked : box17503_11_gram1902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1900_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1902_run (by decide +kernel)

def box17503_11_gram1900 : Tree 11 := .split 0 0x0 1 8 (114613570270901) box17503_11_gram1901 box17503_11_gram1902
private theorem box17503_11_gram1900_checked : box17503_11_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1899_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1900_run box17503_11_gram1900_left_eq box17503_11_gram1900_right_eq box17503_11_gram1901_checked box17503_11_gram1902_checked

private def box17503_11_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1899_right.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a19381438184a082a0431053a851a850a851a4918454a384a140a1a081))).map Grid.toRows)
private def box17503_11_gram1903_run0 : Option (Grid 11) := box17503_11_gram1903_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1903_run0_eq : (box17503_11_gram1899_right.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a19381438184a082a0431053a851a850a851a4918454a384a140a1a081)) = box17503_11_gram1903_run0 := by decide +kernel

private def box17503_11_gram1903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1903_run0.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a19381438184a082a0431053a8))).map Grid.toRows)
private def box17503_11_gram1903_run8 : Option (Grid 11) := box17503_11_gram1903_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1903_run8_eq : (box17503_11_gram1903_run0.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a19381438184a082a0431053a8)) = box17503_11_gram1903_run8 := by decide +kernel

private def box17503_11_gram1903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1903_run8.bind (run row17503Orientation.signs 6 0x843084104310409890529285))).map Grid.toRows)
private def box17503_11_gram1903_run16 : Option (Grid 11) := box17503_11_gram1903_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1903_run16_eq : (box17503_11_gram1903_run8.bind (run row17503Orientation.signs 6 0x843084104310409890529285)) = box17503_11_gram1903_run16 := by decide +kernel

private theorem box17503_11_gram1903_run : box17503_11_gram1899_right.bind (run row17503Orientation.signs 22 0x843084104310409890529285954354a19381438184a082a0431053a851a850a851a4918454a384a140a1a081) = box17503_11_gram1903_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x843084104310409890529285954354a19381438184a082a0431053a851a850a851a4918454a384a140a1a081 box17503_11_gram1903_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x843084104310409890529285954354a19381438184a082a0431053a8 box17503_11_gram1903_run8_eq (box17503_11_gram1903_run16_eq))

def box17503_11_gram1903 : Tree 11 := .close 22 0x843084104310409890529285954354a19381438184a082a0431053a851a850a851a4918454a384a140a1a081
private theorem box17503_11_gram1903_checked : box17503_11_gram1903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1899_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1903_run (by decide +kernel)

def box17503_11_gram1899 : Tree 11 := .split 10 0x904154a0a310431053a850a850a440a1a041a310 8 10 (-37184014893588) box17503_11_gram1900 box17503_11_gram1903
private theorem box17503_11_gram1899_checked : box17503_11_gram1899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1895_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1899_run box17503_11_gram1899_left_eq box17503_11_gram1899_right_eq box17503_11_gram1900_checked box17503_11_gram1903_checked

def box17503_11_gram1895 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a0818031 1 10 (186899799350856) box17503_11_gram1896 box17503_11_gram1899
private theorem box17503_11_gram1895_checked : box17503_11_gram1895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1894_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1895_run box17503_11_gram1895_left_eq box17503_11_gram1895_right_eq box17503_11_gram1896_checked box17503_11_gram1899_checked

private def box17503_11_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1894_right.bind (run row17503Orientation.signs 3 0x84a0a0838031))).map Grid.toRows)
private def box17503_11_gram1904_run0 : Option (Grid 11) := box17503_11_gram1904_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1904_run0_eq : (box17503_11_gram1894_right.bind (run row17503Orientation.signs 3 0x84a0a0838031)) = box17503_11_gram1904_run0 := by decide +kernel

private theorem box17503_11_gram1904_run : box17503_11_gram1894_right.bind (run row17503Orientation.signs 3 0x84a0a0838031) = box17503_11_gram1904_run0 :=
  box17503_11_gram1904_run0_eq

private def box17503_11_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1904_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1904_left : Option (Grid 11) := box17503_11_gram1904_leftRows.map Grid.ofRows
private theorem box17503_11_gram1904_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1904_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1904_left := by decide +kernel

private def box17503_11_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1904_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1904_right : Option (Grid 11) := box17503_11_gram1904_rightRows.map Grid.ofRows
private theorem box17503_11_gram1904_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1904_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1904_right := by decide +kernel

private def box17503_11_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1904_left.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_11_gram1905_run0 : Option (Grid 11) := box17503_11_gram1905_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1905_run0_eq : (box17503_11_gram1904_left.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_11_gram1905_run0 := by decide +kernel

private theorem box17503_11_gram1905_run : box17503_11_gram1904_left.bind (run row17503Orientation.signs 3 0x51a454a151a4) = box17503_11_gram1905_run0 :=
  box17503_11_gram1905_run0_eq

private def box17503_11_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1905_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1905_left : Option (Grid 11) := box17503_11_gram1905_leftRows.map Grid.ofRows
private theorem box17503_11_gram1905_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1905_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1905_left := by decide +kernel

private def box17503_11_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1905_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1905_right : Option (Grid 11) := box17503_11_gram1905_rightRows.map Grid.ofRows
private theorem box17503_11_gram1905_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1905_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1905_right := by decide +kernel

private def box17503_11_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1905_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_11_gram1906_run0 : Option (Grid 11) := box17503_11_gram1906_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1906_run0_eq : (box17503_11_gram1905_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_11_gram1906_run0 := by decide +kernel

private theorem box17503_11_gram1906_run : box17503_11_gram1905_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_11_gram1906_run0 :=
  box17503_11_gram1906_run0_eq

private def box17503_11_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1906_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1906_left : Option (Grid 11) := box17503_11_gram1906_leftRows.map Grid.ofRows
private theorem box17503_11_gram1906_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1906_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1906_left := by decide +kernel

private def box17503_11_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1906_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1906_right : Option (Grid 11) := box17503_11_gram1906_rightRows.map Grid.ofRows
private theorem box17503_11_gram1906_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1906_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1906_right := by decide +kernel

private def box17503_11_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1906_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a25053a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1907_run0 : Option (Grid 11) := box17503_11_gram1907_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1907_run0_eq : (box17503_11_gram1906_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a25053a850a8918484a140a1a381a0818031)) = box17503_11_gram1907_run0 := by decide +kernel

private def box17503_11_gram1907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1907_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a250))).map Grid.toRows)
private def box17503_11_gram1907_run8 : Option (Grid 11) := box17503_11_gram1907_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1907_run8_eq : (box17503_11_gram1907_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a250)) = box17503_11_gram1907_run8 := by decide +kernel

private def box17503_11_gram1907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1907_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_11_gram1907_run16 : Option (Grid 11) := box17503_11_gram1907_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1907_run16_eq : (box17503_11_gram1907_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543)) = box17503_11_gram1907_run16 := by decide +kernel

private theorem box17503_11_gram1907_run : box17503_11_gram1906_left.bind (run row17503Orientation.signs 23 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a25053a850a8918484a140a1a381a0818031) = box17503_11_gram1907_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a25053a850a8918484a140a1a381a0818031 box17503_11_gram1907_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a250 box17503_11_gram1907_run8_eq (box17503_11_gram1907_run16_eq))

def box17503_11_gram1907 : Tree 11 := .close 23 0x8094905292a8a2859285a943954382a0a28554a1a9819381438182a0a25053a850a8918484a140a1a381a0818031
private theorem box17503_11_gram1907_checked : box17503_11_gram1907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1906_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1907_run (by decide +kernel)

private def box17503_11_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1906_right.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a850a8918484a150a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1908_run0 : Option (Grid 11) := box17503_11_gram1908_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run0_eq : (box17503_11_gram1906_right.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a850a8918484a150a1a3819381a0818031)) = box17503_11_gram1908_run0 := by decide +kernel

private def box17503_11_gram1908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1908_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a8))).map Grid.toRows)
private def box17503_11_gram1908_run8 : Option (Grid 11) := box17503_11_gram1908_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run8_eq : (box17503_11_gram1908_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a8)) = box17503_11_gram1908_run8 := by decide +kernel

private def box17503_11_gram1908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1908_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943))).map Grid.toRows)
private def box17503_11_gram1908_run16 : Option (Grid 11) := box17503_11_gram1908_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run16_eq : (box17503_11_gram1908_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943)) = box17503_11_gram1908_run16 := by decide +kernel

private def box17503_11_gram1908_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1908_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285))).map Grid.toRows)
private def box17503_11_gram1908_run24 : Option (Grid 11) := box17503_11_gram1908_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run24_eq : (box17503_11_gram1908_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285)) = box17503_11_gram1908_run24 := by decide +kernel

private def box17503_11_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1908_run24.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a298))).map Grid.toRows)
private def box17503_11_gram1908_run32 : Option (Grid 11) := box17503_11_gram1908_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run32_eq : (box17503_11_gram1908_run24.bind (run row17503Orientation.signs 8 0x9084409390a2a09290524081a94184909180a298)) = box17503_11_gram1908_run32 := by decide +kernel

private def box17503_11_gram1908_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1908_run32.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_11_gram1908_run40 : Option (Grid 11) := box17503_11_gram1908_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1908_run40_eq : (box17503_11_gram1908_run32.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_11_gram1908_run40 := by decide +kernel

private theorem box17503_11_gram1908_run : box17503_11_gram1906_right.bind (run row17503Orientation.signs 42 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a850a8918484a150a1a3819381a0818031) = box17503_11_gram1908_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a850a8918484a150a1a3819381a0818031 box17503_11_gram1908_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a8 box17503_11_gram1908_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943 box17503_11_gram1908_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285 box17503_11_gram1908_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9084409390a2a09290524081a94184909180a298 box17503_11_gram1908_run32_eq (box17503_11_gram1908_run40_eq)))))

def box17503_11_gram1908 : Tree 11 := .close 42 0x9084409390a2a09290524081a94184909180a2988295a2859285905282a095a890a8a285928591a495a3a94382a093a8a285a943938143814081a941903182a053a891a850a8918484a150a1a3819381a0818031
private theorem box17503_11_gram1908_checked : box17503_11_gram1908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1906_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1908_run (by decide +kernel)

def box17503_11_gram1906 : Tree 11 := .split 2 0xa25151a8 1 8 (138831440114157) box17503_11_gram1907 box17503_11_gram1908
private theorem box17503_11_gram1906_checked : box17503_11_gram1906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1905_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1906_run box17503_11_gram1906_left_eq box17503_11_gram1906_right_eq box17503_11_gram1907_checked box17503_11_gram1908_checked

private def box17503_11_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1905_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram1909_run0 : Option (Grid 11) := box17503_11_gram1909_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1909_run0_eq : (box17503_11_gram1905_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a8918484a1a081)) = box17503_11_gram1909_run0 := by decide +kernel

private def box17503_11_gram1909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1909_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1909_run8 : Option (Grid 11) := box17503_11_gram1909_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1909_run8_eq : (box17503_11_gram1909_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1909_run8 := by decide +kernel

private theorem box17503_11_gram1909_run : box17503_11_gram1905_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a251904151a8918484a1a081) = box17503_11_gram1909_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a251904151a8918484a1a081 box17503_11_gram1909_run0_eq (box17503_11_gram1909_run8_eq)

private def box17503_11_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1909_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1909_left : Option (Grid 11) := box17503_11_gram1909_leftRows.map Grid.ofRows
private theorem box17503_11_gram1909_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1909_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1909_left := by decide +kernel

private def box17503_11_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1909_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1909_right : Option (Grid 11) := box17503_11_gram1909_rightRows.map Grid.ofRows
private theorem box17503_11_gram1909_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1909_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1909_right := by decide +kernel

private def box17503_11_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1909_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_11_gram1910_run0 : Option (Grid 11) := box17503_11_gram1910_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1910_run0_eq : (box17503_11_gram1909_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381a08140818031)) = box17503_11_gram1910_run0 := by decide +kernel

private def box17503_11_gram1910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1910_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_11_gram1910_run8 : Option (Grid 11) := box17503_11_gram1910_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1910_run8_eq : (box17503_11_gram1910_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a0)) = box17503_11_gram1910_run8 := by decide +kernel

private def box17503_11_gram1910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1910_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_11_gram1910_run16 : Option (Grid 11) := box17503_11_gram1910_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1910_run16_eq : (box17503_11_gram1910_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_11_gram1910_run16 := by decide +kernel

private theorem box17503_11_gram1910_run : box17503_11_gram1909_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381a08140818031) = box17503_11_gram1910_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381a08140818031 box17503_11_gram1910_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a9819381438182a0 box17503_11_gram1910_run8_eq (box17503_11_gram1910_run16_eq))

def box17503_11_gram1910 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381a08140818031
private theorem box17503_11_gram1910_checked : box17503_11_gram1910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1909_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1910_run (by decide +kernel)

private def box17503_11_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1909_right.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a08150818031))).map Grid.toRows)
private def box17503_11_gram1911_run0 : Option (Grid 11) := box17503_11_gram1911_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1911_run0_eq : (box17503_11_gram1909_right.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a08150818031)) = box17503_11_gram1911_run0 := by decide +kernel

private def box17503_11_gram1911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1911_run0.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_11_gram1911_run8 : Option (Grid 11) := box17503_11_gram1911_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1911_run8_eq : (box17503_11_gram1911_run0.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a8)) = box17503_11_gram1911_run8 := by decide +kernel

private def box17503_11_gram1911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1911_run8.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1911_run16 : Option (Grid 11) := box17503_11_gram1911_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1911_run16_eq : (box17503_11_gram1911_run8.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a2859285a943)) = box17503_11_gram1911_run16 := by decide +kernel

private theorem box17503_11_gram1911_run : box17503_11_gram1909_right.bind (run row17503Orientation.signs 24 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a08150818031) = box17503_11_gram1911_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a08150818031 box17503_11_gram1911_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a8 box17503_11_gram1911_run8_eq (box17503_11_gram1911_run16_eq))

def box17503_11_gram1911 : Tree 11 := .close 24 0x40988094905292a890a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a08150818031
private theorem box17503_11_gram1911_checked : box17503_11_gram1911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1909_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1911_run (by decide +kernel)

def box17503_11_gram1909 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a251904151a8918484a1a081 1 8 (138831440114157) box17503_11_gram1910 box17503_11_gram1911
private theorem box17503_11_gram1909_checked : box17503_11_gram1909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1905_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1909_run box17503_11_gram1909_left_eq box17503_11_gram1909_right_eq box17503_11_gram1910_checked box17503_11_gram1911_checked

def box17503_11_gram1905 : Tree 11 := .split 3 0x51a454a151a4 8 10 (-37184014893588) box17503_11_gram1906 box17503_11_gram1909
private theorem box17503_11_gram1905_checked : box17503_11_gram1905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1904_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1905_run box17503_11_gram1905_left_eq box17503_11_gram1905_right_eq box17503_11_gram1906_checked box17503_11_gram1909_checked

private def box17503_11_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1904_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a051a454a1a27151a851a4718387a1a041a031a310))).map Grid.toRows)
private def box17503_11_gram1912_run0 : Option (Grid 11) := box17503_11_gram1912_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1912_run0_eq : (box17503_11_gram1904_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a051a454a1a27151a851a4718387a1a041a031a310)) = box17503_11_gram1912_run0 := by decide +kernel

private def box17503_11_gram1912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1912_run0.bind (run row17503Orientation.signs 6 0xa28551a454a182a051a454a1))).map Grid.toRows)
private def box17503_11_gram1912_run8 : Option (Grid 11) := box17503_11_gram1912_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1912_run8_eq : (box17503_11_gram1912_run0.bind (run row17503Orientation.signs 6 0xa28551a454a182a051a454a1)) = box17503_11_gram1912_run8 := by decide +kernel

private theorem box17503_11_gram1912_run : box17503_11_gram1904_right.bind (run row17503Orientation.signs 14 0xa28551a454a182a051a454a1a27151a851a4718387a1a041a031a310) = box17503_11_gram1912_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28551a454a182a051a454a1a27151a851a4718387a1a041a031a310 box17503_11_gram1912_run0_eq (box17503_11_gram1912_run8_eq)

private def box17503_11_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1912_run8 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1912_left : Option (Grid 11) := box17503_11_gram1912_leftRows.map Grid.ofRows
private theorem box17503_11_gram1912_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1912_run8 0 0 8 10 (-37184014893588) false = box17503_11_gram1912_left := by decide +kernel

private def box17503_11_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1912_run8 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1912_right : Option (Grid 11) := box17503_11_gram1912_rightRows.map Grid.ofRows
private theorem box17503_11_gram1912_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1912_run8 0 0 8 10 (-37184014893588) true = box17503_11_gram1912_right := by decide +kernel

private def box17503_11_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1912_left.bind (run row17503Orientation.signs 8 0x91a4a98153a891a487a3a371a94191a8a28591a4718387a184a150a1))).map Grid.toRows)
private def box17503_11_gram1913_run0 : Option (Grid 11) := box17503_11_gram1913_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1913_run0_eq : (box17503_11_gram1912_left.bind (run row17503Orientation.signs 8 0x91a4a98153a891a487a3a371a94191a8a28591a4718387a184a150a1)) = box17503_11_gram1913_run0 := by decide +kernel

private def box17503_11_gram1913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1913_run0.bind (run row17503Orientation.signs 6 0x91a4a98153a891a487a3a371))).map Grid.toRows)
private def box17503_11_gram1913_run8 : Option (Grid 11) := box17503_11_gram1913_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1913_run8_eq : (box17503_11_gram1913_run0.bind (run row17503Orientation.signs 6 0x91a4a98153a891a487a3a371)) = box17503_11_gram1913_run8 := by decide +kernel

private theorem box17503_11_gram1913_run : box17503_11_gram1912_left.bind (run row17503Orientation.signs 14 0x91a4a98153a891a487a3a371a94191a8a28591a4718387a184a150a1) = box17503_11_gram1913_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a98153a891a487a3a371a94191a8a28591a4718387a184a150a1 box17503_11_gram1913_run0_eq (box17503_11_gram1913_run8_eq)

private def box17503_11_gram1913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1913_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1913_left : Option (Grid 11) := box17503_11_gram1913_leftRows.map Grid.ofRows
private theorem box17503_11_gram1913_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1913_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1913_left := by decide +kernel

private def box17503_11_gram1913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1913_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1913_right : Option (Grid 11) := box17503_11_gram1913_rightRows.map Grid.ofRows
private theorem box17503_11_gram1913_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1913_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1913_right := by decide +kernel

private def box17503_11_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1913_left.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183a0839083a94384a1a981938143818031))).map Grid.toRows)
private def box17503_11_gram1914_run0 : Option (Grid 11) := box17503_11_gram1914_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1914_run0_eq : (box17503_11_gram1913_left.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183a0839083a94384a1a981938143818031)) = box17503_11_gram1914_run0 := by decide +kernel

private def box17503_11_gram1914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1914_run0.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183))).map Grid.toRows)
private def box17503_11_gram1914_run8 : Option (Grid 11) := box17503_11_gram1914_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1914_run8_eq : (box17503_11_gram1914_run0.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183)) = box17503_11_gram1914_run8 := by decide +kernel

private def box17503_11_gram1914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1914_run8.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a94360529781))).map Grid.toRows)
private def box17503_11_gram1914_run16 : Option (Grid 11) := box17503_11_gram1914_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1914_run16_eq : (box17503_11_gram1914_run8.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a94360529781)) = box17503_11_gram1914_run16 := by decide +kernel

private def box17503_11_gram1914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1914_run16.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a7))).map Grid.toRows)
private def box17503_11_gram1914_run24 : Option (Grid 11) := box17503_11_gram1914_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1914_run24_eq : (box17503_11_gram1914_run16.bind (run row17503Orientation.signs 8 0x1053509290529271726121306120321032a993a890a8619886a7)) = box17503_11_gram1914_run24 := by decide +kernel

private def box17503_11_gram1914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1914_run24.bind (run row17503Orientation.signs 5 0x10535092905292717261))).map Grid.toRows)
private def box17503_11_gram1914_run32 : Option (Grid 11) := box17503_11_gram1914_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1914_run32_eq : (box17503_11_gram1914_run24.bind (run row17503Orientation.signs 5 0x10535092905292717261)) = box17503_11_gram1914_run32 := by decide +kernel

private theorem box17503_11_gram1914_run : box17503_11_gram1913_left.bind (run row17503Orientation.signs 37 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183a0839083a94384a1a981938143818031) = box17503_11_gram1914_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183a0839083a94384a1a981938143818031 box17503_11_gram1914_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183 box17503_11_gram1914_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a94360529781 box17503_11_gram1914_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x1053509290529271726121306120321032a993a890a8619886a7 box17503_11_gram1914_run24_eq (box17503_11_gram1914_run32_eq))))

def box17503_11_gram1914 : Tree 11 := .close 37 0x1053509290529271726121306120321032a993a890a8619886a77296a285928591a495a3a943605297814381a37182a0215093a851a850a87183a0839083a94384a1a981938143818031
private theorem box17503_11_gram1914_checked : box17503_11_gram1914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1913_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1914_run (by decide +kernel)

private def box17503_11_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1913_right.bind (run row17503Orientation.signs 8 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a98193814381))).map Grid.toRows)
private def box17503_11_gram1915_run0 : Option (Grid 11) := box17503_11_gram1915_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1915_run0_eq : (box17503_11_gram1913_right.bind (run row17503Orientation.signs 8 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a98193814381)) = box17503_11_gram1915_run0 := by decide +kernel

private def box17503_11_gram1915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1915_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a8))).map Grid.toRows)
private def box17503_11_gram1915_run8 : Option (Grid 11) := box17503_11_gram1915_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1915_run8_eq : (box17503_11_gram1915_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a8)) = box17503_11_gram1915_run8 := by decide +kernel

private def box17503_11_gram1915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1915_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a29821988295a285))).map Grid.toRows)
private def box17503_11_gram1915_run16 : Option (Grid 11) := box17503_11_gram1915_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1915_run16_eq : (box17503_11_gram1915_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a29821988295a285)) = box17503_11_gram1915_run16 := by decide +kernel

private theorem box17503_11_gram1915_run : box17503_11_gram1913_right.bind (run row17503Orientation.signs 23 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a98193814381) = box17503_11_gram1915_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a98193814381 box17503_11_gram1915_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a8 box17503_11_gram1915_run8_eq (box17503_11_gram1915_run16_eq))

def box17503_11_gram1915 : Tree 11 := .close 23 0x321032a921a9a29821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a98193814381
private theorem box17503_11_gram1915_checked : box17503_11_gram1915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1913_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1915_run (by decide +kernel)

def box17503_11_gram1913 : Tree 11 := .split 14 0x91a4a98153a891a487a3a371a94191a8a28591a4718387a184a150a1 1 8 (138831440114157) box17503_11_gram1914 box17503_11_gram1915
private theorem box17503_11_gram1913_checked : box17503_11_gram1913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1912_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1913_run box17503_11_gram1913_left_eq box17503_11_gram1913_right_eq box17503_11_gram1914_checked box17503_11_gram1915_checked

private def box17503_11_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1912_right.bind (run row17503Orientation.signs 7 0x91a450a1a981a28591a487a382a0))).map Grid.toRows)
private def box17503_11_gram1916_run0 : Option (Grid 11) := box17503_11_gram1916_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1916_run0_eq : (box17503_11_gram1912_right.bind (run row17503Orientation.signs 7 0x91a450a1a981a28591a487a382a0)) = box17503_11_gram1916_run0 := by decide +kernel

private theorem box17503_11_gram1916_run : box17503_11_gram1912_right.bind (run row17503Orientation.signs 7 0x91a450a1a981a28591a487a382a0) = box17503_11_gram1916_run0 :=
  box17503_11_gram1916_run0_eq

private def box17503_11_gram1916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1916_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1916_left : Option (Grid 11) := box17503_11_gram1916_leftRows.map Grid.ofRows
private theorem box17503_11_gram1916_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1916_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1916_left := by decide +kernel

private def box17503_11_gram1916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1916_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1916_right : Option (Grid 11) := box17503_11_gram1916_rightRows.map Grid.ofRows
private theorem box17503_11_gram1916_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1916_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1916_right := by decide +kernel

private def box17503_11_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1916_left.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381904182a053a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1917_run0 : Option (Grid 11) := box17503_11_gram1917_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1917_run0_eq : (box17503_11_gram1916_left.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381904182a053a850a8918484a140a1a381a0818031)) = box17503_11_gram1917_run0 := by decide +kernel

private def box17503_11_gram1917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1917_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381904182a0))).map Grid.toRows)
private def box17503_11_gram1917_run8 : Option (Grid 11) := box17503_11_gram1917_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1917_run8_eq : (box17503_11_gram1917_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381904182a0)) = box17503_11_gram1917_run8 := by decide +kernel

private def box17503_11_gram1917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1917_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_11_gram1917_run16 : Option (Grid 11) := box17503_11_gram1917_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1917_run16_eq : (box17503_11_gram1917_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_11_gram1917_run16 := by decide +kernel

private theorem box17503_11_gram1917_run : box17503_11_gram1916_left.bind (run row17503Orientation.signs 20 0x8094905292a8a285928595a3a943a98193814381904182a053a850a8918484a140a1a381a0818031) = box17503_11_gram1917_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a285928595a3a943a98193814381904182a053a850a8918484a140a1a381a0818031 box17503_11_gram1917_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a285928595a3a943a98193814381904182a0 box17503_11_gram1917_run8_eq (box17503_11_gram1917_run16_eq))

def box17503_11_gram1917 : Tree 11 := .close 20 0x8094905292a8a285928595a3a943a98193814381904182a053a850a8918484a140a1a381a0818031
private theorem box17503_11_gram1917_checked : box17503_11_gram1917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1916_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1917_run (by decide +kernel)

private def box17503_11_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1916_right.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a47183a08387a184a1a981a08150818031))).map Grid.toRows)
private def box17503_11_gram1918_run0 : Option (Grid 11) := box17503_11_gram1918_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1918_run0_eq : (box17503_11_gram1916_right.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a47183a08387a184a1a981a08150818031)) = box17503_11_gram1918_run0 := by decide +kernel

private def box17503_11_gram1918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1918_run0.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a4))).map Grid.toRows)
private def box17503_11_gram1918_run8 : Option (Grid 11) := box17503_11_gram1918_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1918_run8_eq : (box17503_11_gram1918_run0.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a4)) = box17503_11_gram1918_run8 := by decide +kernel

private def box17503_11_gram1918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1918_run8.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381))).map Grid.toRows)
private def box17503_11_gram1918_run16 : Option (Grid 11) := box17503_11_gram1918_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1918_run16_eq : (box17503_11_gram1918_run8.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381)) = box17503_11_gram1918_run16 := by decide +kernel

private def box17503_11_gram1918_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1918_run16.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a285))).map Grid.toRows)
private def box17503_11_gram1918_run24 : Option (Grid 11) := box17503_11_gram1918_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1918_run24_eq : (box17503_11_gram1918_run16.bind (run row17503Orientation.signs 8 0x8094409390839052927172512130321032a997a875a893a8a285)) = box17503_11_gram1918_run24 := by decide +kernel

private def box17503_11_gram1918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1918_run24.bind (run row17503Orientation.signs 5 0x80944093908390529271))).map Grid.toRows)
private def box17503_11_gram1918_run32 : Option (Grid 11) := box17503_11_gram1918_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1918_run32_eq : (box17503_11_gram1918_run24.bind (run row17503Orientation.signs 5 0x80944093908390529271)) = box17503_11_gram1918_run32 := by decide +kernel

private theorem box17503_11_gram1918_run : box17503_11_gram1916_right.bind (run row17503Orientation.signs 37 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a47183a08387a184a1a981a08150818031) = box17503_11_gram1918_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a47183a08387a184a1a981a08150818031 box17503_11_gram1918_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a4 box17503_11_gram1918_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381 box17503_11_gram1918_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390839052927172512130321032a997a875a893a8a285 box17503_11_gram1918_run24_eq (box17503_11_gram1918_run32_eq))))

def box17503_11_gram1918 : Tree 11 := .close 37 0x8094409390839052927172512130321032a997a875a893a8a28591a451a495a3a94354a140a193814381a37182a0215053a891a851a850a891a47183a08387a184a1a981a08150818031
private theorem box17503_11_gram1918_checked : box17503_11_gram1918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1916_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1918_run (by decide +kernel)

def box17503_11_gram1916 : Tree 11 := .split 7 0x91a450a1a981a28591a487a382a0 1 8 (138831440114157) box17503_11_gram1917 box17503_11_gram1918
private theorem box17503_11_gram1916_checked : box17503_11_gram1916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1912_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1916_run box17503_11_gram1916_left_eq box17503_11_gram1916_right_eq box17503_11_gram1917_checked box17503_11_gram1918_checked

def box17503_11_gram1912 : Tree 11 := .split 14 0xa28551a454a182a051a454a1a27151a851a4718387a1a041a031a310 8 10 (-37184014893588) box17503_11_gram1913 box17503_11_gram1916
private theorem box17503_11_gram1912_checked : box17503_11_gram1912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1904_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1912_run box17503_11_gram1912_left_eq box17503_11_gram1912_right_eq box17503_11_gram1913_checked box17503_11_gram1916_checked

def box17503_11_gram1904 : Tree 11 := .split 3 0x84a0a0838031 1 10 (186899799350856) box17503_11_gram1905 box17503_11_gram1912
private theorem box17503_11_gram1904_checked : box17503_11_gram1904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1894_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1904_run box17503_11_gram1904_left_eq box17503_11_gram1904_right_eq box17503_11_gram1905_checked box17503_11_gram1912_checked

def box17503_11_gram1894 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1895 box17503_11_gram1904
theorem box17503_11_gram1894_checked : box17503_11_gram1894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1893_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1894_run box17503_11_gram1894_left_eq box17503_11_gram1894_right_eq box17503_11_gram1895_checked box17503_11_gram1904_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

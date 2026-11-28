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
private theorem box17503_13_gram2190_run : box17503_13_gram2189_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2189_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2189_left

private def box17503_13_gram2190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2189_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2190_left : Option (Grid 11) := box17503_13_gram2190_leftRows.map Grid.ofRows
private theorem box17503_13_gram2190_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2189_left 0 0 1 8 (128102879811978) false = box17503_13_gram2190_left := by decide +kernel

private def box17503_13_gram2190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2189_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2190_right : Option (Grid 11) := box17503_13_gram2190_rightRows.map Grid.ofRows
private theorem box17503_13_gram2190_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2189_left 0 0 1 8 (128102879811978) true = box17503_13_gram2190_right := by decide +kernel

private def box17503_13_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2190_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram2191_run0 : Option (Grid 11) := box17503_13_gram2191_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2191_run0_eq : (box17503_13_gram2190_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram2191_run0 := by decide +kernel

private theorem box17503_13_gram2191_run : box17503_13_gram2190_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram2191_run0 :=
  box17503_13_gram2191_run0_eq

private def box17503_13_gram2191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2191_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2191_left : Option (Grid 11) := box17503_13_gram2191_leftRows.map Grid.ofRows
private theorem box17503_13_gram2191_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2191_run0 0 0 1 10 (187858038704699) false = box17503_13_gram2191_left := by decide +kernel

private def box17503_13_gram2191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2191_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2191_right : Option (Grid 11) := box17503_13_gram2191_rightRows.map Grid.ofRows
private theorem box17503_13_gram2191_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2191_run0 0 0 1 10 (187858038704699) true = box17503_13_gram2191_right := by decide +kernel

private def box17503_13_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2191_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a482a0a285904154a082a0a310431040a1a081))).map Grid.toRows)
private def box17503_13_gram2192_run0 : Option (Grid 11) := box17503_13_gram2192_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2192_run0_eq : (box17503_13_gram2191_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a482a0a285904154a082a0a310431040a1a081)) = box17503_13_gram2192_run0 := by decide +kernel

private def box17503_13_gram2192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2192_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a482a0))).map Grid.toRows)
private def box17503_13_gram2192_run8 : Option (Grid 11) := box17503_13_gram2192_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2192_run8_eq : (box17503_13_gram2192_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a482a0)) = box17503_13_gram2192_run8 := by decide +kernel

private theorem box17503_13_gram2192_run : box17503_13_gram2191_left.bind (run row17503Orientation.signs 14 0x82a0a28582a0a28551a482a0a285904154a082a0a310431040a1a081) = box17503_13_gram2192_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a28582a0a28551a482a0a285904154a082a0a310431040a1a081 box17503_13_gram2192_run0_eq (box17503_13_gram2192_run8_eq)

private def box17503_13_gram2192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2192_run8 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2192_left : Option (Grid 11) := box17503_13_gram2192_leftRows.map Grid.ofRows
private theorem box17503_13_gram2192_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2192_run8 0 0 8 10 (-39324364909653) false = box17503_13_gram2192_left := by decide +kernel

private def box17503_13_gram2192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2192_run8 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2192_right : Option (Grid 11) := box17503_13_gram2192_rightRows.map Grid.ofRows
private theorem box17503_13_gram2192_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2192_run8 0 0 8 10 (-39324364909653) true = box17503_13_gram2192_right := by decide +kernel

private def box17503_13_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2192_left.bind (run row17503Orientation.signs 7 0x54a153a832a851a8a285918484a0))).map Grid.toRows)
private def box17503_13_gram2193_run0 : Option (Grid 11) := box17503_13_gram2193_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2193_run0_eq : (box17503_13_gram2192_left.bind (run row17503Orientation.signs 7 0x54a153a832a851a8a285918484a0)) = box17503_13_gram2193_run0 := by decide +kernel

private theorem box17503_13_gram2193_run : box17503_13_gram2192_left.bind (run row17503Orientation.signs 7 0x54a153a832a851a8a285918484a0) = box17503_13_gram2193_run0 :=
  box17503_13_gram2193_run0_eq

private def box17503_13_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2193_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2193_left : Option (Grid 11) := box17503_13_gram2193_leftRows.map Grid.ofRows
private theorem box17503_13_gram2193_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2193_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2193_left := by decide +kernel

private def box17503_13_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2193_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2193_right : Option (Grid 11) := box17503_13_gram2193_rightRows.map Grid.ofRows
private theorem box17503_13_gram2193_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2193_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2193_right := by decide +kernel

private def box17503_13_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2193_left.bind (run row17503Orientation.signs 8 0x409390524381408184a0958093a892a890a850a892a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2194_run0 : Option (Grid 11) := box17503_13_gram2194_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2194_run0_eq : (box17503_13_gram2193_left.bind (run row17503Orientation.signs 8 0x409390524381408184a0958093a892a890a850a892a3a943a981a38193814381a0818031)) = box17503_13_gram2194_run0 := by decide +kernel

private def box17503_13_gram2194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2194_run0.bind (run row17503Orientation.signs 8 0x409390524381408184a0958093a892a890a850a8))).map Grid.toRows)
private def box17503_13_gram2194_run8 : Option (Grid 11) := box17503_13_gram2194_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2194_run8_eq : (box17503_13_gram2194_run0.bind (run row17503Orientation.signs 8 0x409390524381408184a0958093a892a890a850a8)) = box17503_13_gram2194_run8 := by decide +kernel

private def box17503_13_gram2194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2194_run8.bind (run row17503Orientation.signs 2 0x40939052))).map Grid.toRows)
private def box17503_13_gram2194_run16 : Option (Grid 11) := box17503_13_gram2194_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2194_run16_eq : (box17503_13_gram2194_run8.bind (run row17503Orientation.signs 2 0x40939052)) = box17503_13_gram2194_run16 := by decide +kernel

private theorem box17503_13_gram2194_run : box17503_13_gram2193_left.bind (run row17503Orientation.signs 18 0x409390524381408184a0958093a892a890a850a892a3a943a981a38193814381a0818031) = box17503_13_gram2194_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409390524381408184a0958093a892a890a850a892a3a943a981a38193814381a0818031 box17503_13_gram2194_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409390524381408184a0958093a892a890a850a8 box17503_13_gram2194_run8_eq (box17503_13_gram2194_run16_eq))

def box17503_13_gram2194 : Tree 11 := .close 18 0x409390524381408184a0958093a892a890a850a892a3a943a981a38193814381a0818031
private theorem box17503_13_gram2194_checked : box17503_13_gram2194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2193_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2194_run (by decide +kernel)

private def box17503_13_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2193_right.bind (run row17503Orientation.signs 8 0x8094905292a850a892a3a9439543a98193814381))).map Grid.toRows)
private def box17503_13_gram2195_run0 : Option (Grid 11) := box17503_13_gram2195_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2195_run0_eq : (box17503_13_gram2193_right.bind (run row17503Orientation.signs 8 0x8094905292a850a892a3a9439543a98193814381)) = box17503_13_gram2195_run0 := by decide +kernel

private def box17503_13_gram2195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2195_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_13_gram2195_run8 : Option (Grid 11) := box17503_13_gram2195_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2195_run8_eq : (box17503_13_gram2195_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_13_gram2195_run8 := by decide +kernel

private theorem box17503_13_gram2195_run : box17503_13_gram2193_right.bind (run row17503Orientation.signs 10 0x8094905292a850a892a3a9439543a98193814381) = box17503_13_gram2195_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905292a850a892a3a9439543a98193814381 box17503_13_gram2195_run0_eq (box17503_13_gram2195_run8_eq)

def box17503_13_gram2195 : Tree 11 := .close 10 0x8094905292a850a892a3a9439543a98193814381
private theorem box17503_13_gram2195_checked : box17503_13_gram2195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2193_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2195_run (by decide +kernel)

def box17503_13_gram2193 : Tree 11 := .split 7 0x54a153a832a851a8a285918484a0 1 8 (116080718971593) box17503_13_gram2194 box17503_13_gram2195
private theorem box17503_13_gram2193_checked : box17503_13_gram2193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2192_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2193_run box17503_13_gram2193_left_eq box17503_13_gram2193_right_eq box17503_13_gram2194_checked box17503_13_gram2195_checked

private def box17503_13_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2192_right.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310431053a851a850a8918440a1a08184a0))).map Grid.toRows)
private def box17503_13_gram2196_run0 : Option (Grid 11) := box17503_13_gram2196_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2196_run0_eq : (box17503_13_gram2192_right.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310431053a851a850a8918440a1a08184a0)) = box17503_13_gram2196_run0 := by decide +kernel

private def box17503_13_gram2196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2196_run0.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310))).map Grid.toRows)
private def box17503_13_gram2196_run8 : Option (Grid 11) := box17503_13_gram2196_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2196_run8_eq : (box17503_13_gram2196_run0.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310)) = box17503_13_gram2196_run8 := by decide +kernel

private def box17503_13_gram2196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2196_run8.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a2859285))).map Grid.toRows)
private def box17503_13_gram2196_run16 : Option (Grid 11) := box17503_13_gram2196_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2196_run16_eq : (box17503_13_gram2196_run8.bind (run row17503Orientation.signs 8 0xa0929052a9409540a92092a890a8a298a9439052a9819381a2859285)) = box17503_13_gram2196_run16 := by decide +kernel

private def box17503_13_gram2196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2196_run16.bind (run row17503Orientation.signs 6 0xa0929052a9409540a92092a8))).map Grid.toRows)
private def box17503_13_gram2196_run24 : Option (Grid 11) := box17503_13_gram2196_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2196_run24_eq : (box17503_13_gram2196_run16.bind (run row17503Orientation.signs 6 0xa0929052a9409540a92092a8)) = box17503_13_gram2196_run24 := by decide +kernel

private theorem box17503_13_gram2196_run : box17503_13_gram2192_right.bind (run row17503Orientation.signs 30 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310431053a851a850a8918440a1a08184a0) = box17503_13_gram2196_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310431053a851a850a8918440a1a08184a0 box17503_13_gram2196_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310 box17503_13_gram2196_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa0929052a9409540a92092a890a8a298a9439052a9819381a2859285 box17503_13_gram2196_run16_eq (box17503_13_gram2196_run24_eq)))

def box17503_13_gram2196 : Tree 11 := .close 30 0xa0929052a9409540a92092a890a8a298a9439052a9819381a28592859184954354a19381438184a082a0a310431053a851a850a8918440a1a08184a0
private theorem box17503_13_gram2196_checked : box17503_13_gram2196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2192_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2196_run (by decide +kernel)

def box17503_13_gram2192 : Tree 11 := .split 14 0x82a0a28582a0a28551a482a0a285904154a082a0a310431040a1a081 8 10 (-39324364909653) box17503_13_gram2193 box17503_13_gram2196
private theorem box17503_13_gram2192_checked : box17503_13_gram2192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2191_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2192_run box17503_13_gram2192_left_eq box17503_13_gram2192_right_eq box17503_13_gram2193_checked box17503_13_gram2196_checked

private def box17503_13_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2191_right.bind (run row17503Orientation.signs 8 0xa28582a050a487a340a1a271a341a041))).map Grid.toRows)
private def box17503_13_gram2197_run0 : Option (Grid 11) := box17503_13_gram2197_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2197_run0_eq : (box17503_13_gram2191_right.bind (run row17503Orientation.signs 8 0xa28582a050a487a340a1a271a341a041)) = box17503_13_gram2197_run0 := by decide +kernel

private theorem box17503_13_gram2197_run : box17503_13_gram2191_right.bind (run row17503Orientation.signs 8 0xa28582a050a487a340a1a271a341a041) = box17503_13_gram2197_run0 :=
  box17503_13_gram2197_run0_eq

private def box17503_13_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2197_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2197_left : Option (Grid 11) := box17503_13_gram2197_leftRows.map Grid.ofRows
private theorem box17503_13_gram2197_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2197_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2197_left := by decide +kernel

private def box17503_13_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2197_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2197_right : Option (Grid 11) := box17503_13_gram2197_rightRows.map Grid.ofRows
private theorem box17503_13_gram2197_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2197_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2197_right := by decide +kernel

private def box17503_13_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2197_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram2198_run0 : Option (Grid 11) := box17503_13_gram2198_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2198_run0_eq : (box17503_13_gram2197_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram2198_run0 := by decide +kernel

private theorem box17503_13_gram2198_run : box17503_13_gram2197_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram2198_run0 :=
  box17503_13_gram2198_run0_eq

private def box17503_13_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2198_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2198_left : Option (Grid 11) := box17503_13_gram2198_leftRows.map Grid.ofRows
private theorem box17503_13_gram2198_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2198_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2198_left := by decide +kernel

private def box17503_13_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2198_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2198_right : Option (Grid 11) := box17503_13_gram2198_rightRows.map Grid.ofRows
private theorem box17503_13_gram2198_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2198_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2198_right := by decide +kernel

private def box17503_13_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2198_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2199_run0 : Option (Grid 11) := box17503_13_gram2199_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2199_run0_eq : (box17503_13_gram2198_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031)) = box17503_13_gram2199_run0 := by decide +kernel

private def box17503_13_gram2199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2199_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_13_gram2199_run8 : Option (Grid 11) := box17503_13_gram2199_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2199_run8_eq : (box17503_13_gram2199_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0)) = box17503_13_gram2199_run8 := by decide +kernel

private def box17503_13_gram2199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2199_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298))).map Grid.toRows)
private def box17503_13_gram2199_run16 : Option (Grid 11) := box17503_13_gram2199_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2199_run16_eq : (box17503_13_gram2199_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298)) = box17503_13_gram2199_run16 := by decide +kernel

private theorem box17503_13_gram2199_run : box17503_13_gram2198_left.bind (run row17503Orientation.signs 19 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031) = box17503_13_gram2199_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031 box17503_13_gram2199_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a992a8a298a285928595a3a943a9819381438182a0 box17503_13_gram2199_run8_eq (box17503_13_gram2199_run16_eq))

def box17503_13_gram2199 : Tree 11 := .close 19 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031
private theorem box17503_13_gram2199_checked : box17503_13_gram2199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2198_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2199_run (by decide +kernel)

private def box17503_13_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2198_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram2200_run0 : Option (Grid 11) := box17503_13_gram2200_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2200_run0_eq : (box17503_13_gram2198_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031)) = box17503_13_gram2200_run0 := by decide +kernel

private def box17503_13_gram2200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2200_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081a37182a0))).map Grid.toRows)
private def box17503_13_gram2200_run8 : Option (Grid 11) := box17503_13_gram2200_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2200_run8_eq : (box17503_13_gram2200_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081a37182a0)) = box17503_13_gram2200_run8 := by decide +kernel

private def box17503_13_gram2200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2200_run8.bind (run row17503Orientation.signs 5 0x4098905292a8a2859285))).map Grid.toRows)
private def box17503_13_gram2200_run16 : Option (Grid 11) := box17503_13_gram2200_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2200_run16_eq : (box17503_13_gram2200_run8.bind (run row17503Orientation.signs 5 0x4098905292a8a2859285)) = box17503_13_gram2200_run16 := by decide +kernel

private theorem box17503_13_gram2200_run : box17503_13_gram2198_right.bind (run row17503Orientation.signs 21 0x4098905292a8a285928595a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031) = box17503_13_gram2200_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4098905292a8a285928595a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031 box17503_13_gram2200_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4098905292a8a285928595a3a943a981938143814081a37182a0 box17503_13_gram2200_run8_eq (box17503_13_gram2200_run16_eq))

def box17503_13_gram2200 : Tree 11 := .close 21 0x4098905292a8a285928595a3a943a981938143814081a37182a053a850a89184718387a184a1a0818031
private theorem box17503_13_gram2200_checked : box17503_13_gram2200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2198_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2200_run (by decide +kernel)

def box17503_13_gram2198 : Tree 11 := .split 1 0xa285 1 8 (116080718971593) box17503_13_gram2199 box17503_13_gram2200
private theorem box17503_13_gram2198_checked : box17503_13_gram2198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2197_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2198_run box17503_13_gram2198_left_eq box17503_13_gram2198_right_eq box17503_13_gram2199_checked box17503_13_gram2200_checked

private def box17503_13_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2197_right.bind (run row17503Orientation.signs 8 0xa285904184a082a0431095a853a832a8a285918484a140a1a08182a0))).map Grid.toRows)
private def box17503_13_gram2201_run0 : Option (Grid 11) := box17503_13_gram2201_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2201_run0_eq : (box17503_13_gram2197_right.bind (run row17503Orientation.signs 8 0xa285904184a082a0431095a853a832a8a285918484a140a1a08182a0)) = box17503_13_gram2201_run0 := by decide +kernel

private def box17503_13_gram2201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2201_run0.bind (run row17503Orientation.signs 6 0xa285904184a082a0431095a8))).map Grid.toRows)
private def box17503_13_gram2201_run8 : Option (Grid 11) := box17503_13_gram2201_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2201_run8_eq : (box17503_13_gram2201_run0.bind (run row17503Orientation.signs 6 0xa285904184a082a0431095a8)) = box17503_13_gram2201_run8 := by decide +kernel

private theorem box17503_13_gram2201_run : box17503_13_gram2197_right.bind (run row17503Orientation.signs 14 0xa285904184a082a0431095a853a832a8a285918484a140a1a08182a0) = box17503_13_gram2201_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa285904184a082a0431095a853a832a8a285918484a140a1a08182a0 box17503_13_gram2201_run0_eq (box17503_13_gram2201_run8_eq)

private def box17503_13_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2201_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2201_left : Option (Grid 11) := box17503_13_gram2201_leftRows.map Grid.ofRows
private theorem box17503_13_gram2201_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2201_run8 0 0 1 8 (116080718971593) false = box17503_13_gram2201_left := by decide +kernel

private def box17503_13_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2201_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2201_right : Option (Grid 11) := box17503_13_gram2201_rightRows.map Grid.ofRows
private theorem box17503_13_gram2201_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2201_run8 0 0 1 8 (116080718971593) true = box17503_13_gram2201_right := by decide +kernel

private def box17503_13_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2201_left.bind (run row17503Orientation.signs 8 0x932132a02130a31032a993a891a8a29892a3a943a981a38193814381a081))).map Grid.toRows)
private def box17503_13_gram2202_run0 : Option (Grid 11) := box17503_13_gram2202_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2202_run0_eq : (box17503_13_gram2201_left.bind (run row17503Orientation.signs 8 0x932132a02130a31032a993a891a8a29892a3a943a981a38193814381a081)) = box17503_13_gram2202_run0 := by decide +kernel

private def box17503_13_gram2202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2202_run0.bind (run row17503Orientation.signs 7 0x932132a02130a31032a993a891a8))).map Grid.toRows)
private def box17503_13_gram2202_run8 : Option (Grid 11) := box17503_13_gram2202_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2202_run8_eq : (box17503_13_gram2202_run0.bind (run row17503Orientation.signs 7 0x932132a02130a31032a993a891a8)) = box17503_13_gram2202_run8 := by decide +kernel

private theorem box17503_13_gram2202_run : box17503_13_gram2201_left.bind (run row17503Orientation.signs 15 0x932132a02130a31032a993a891a8a29892a3a943a981a38193814381a081) = box17503_13_gram2202_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x932132a02130a31032a993a891a8a29892a3a943a981a38193814381a081 box17503_13_gram2202_run0_eq (box17503_13_gram2202_run8_eq)

def box17503_13_gram2202 : Tree 11 := .close 15 0x932132a02130a31032a993a891a8a29892a3a943a981a38193814381a081
private theorem box17503_13_gram2202_checked : box17503_13_gram2202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2201_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2202_run (by decide +kernel)

private def box17503_13_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2201_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8928595a3a943a981a381938143818031))).map Grid.toRows)
private def box17503_13_gram2203_run0 : Option (Grid 11) := box17503_13_gram2203_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2203_run0_eq : (box17503_13_gram2201_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8928595a3a943a981a381938143818031)) = box17503_13_gram2203_run0 := by decide +kernel

private def box17503_13_gram2203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2203_run0.bind (run row17503Orientation.signs 4 0x905292a890a850a8))).map Grid.toRows)
private def box17503_13_gram2203_run8 : Option (Grid 11) := box17503_13_gram2203_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2203_run8_eq : (box17503_13_gram2203_run0.bind (run row17503Orientation.signs 4 0x905292a890a850a8)) = box17503_13_gram2203_run8 := by decide +kernel

private theorem box17503_13_gram2203_run : box17503_13_gram2201_right.bind (run row17503Orientation.signs 12 0x905292a890a850a8928595a3a943a981a381938143818031) = box17503_13_gram2203_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a890a850a8928595a3a943a981a381938143818031 box17503_13_gram2203_run0_eq (box17503_13_gram2203_run8_eq)

def box17503_13_gram2203 : Tree 11 := .close 12 0x905292a890a850a8928595a3a943a981a381938143818031
private theorem box17503_13_gram2203_checked : box17503_13_gram2203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2201_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2203_run (by decide +kernel)

def box17503_13_gram2201 : Tree 11 := .split 14 0xa285904184a082a0431095a853a832a8a285918484a140a1a08182a0 1 8 (116080718971593) box17503_13_gram2202 box17503_13_gram2203
private theorem box17503_13_gram2201_checked : box17503_13_gram2201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2197_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2201_run box17503_13_gram2201_left_eq box17503_13_gram2201_right_eq box17503_13_gram2202_checked box17503_13_gram2203_checked

def box17503_13_gram2197 : Tree 11 := .split 8 0xa28582a050a487a340a1a271a341a041 8 10 (-39324364909653) box17503_13_gram2198 box17503_13_gram2201
private theorem box17503_13_gram2197_checked : box17503_13_gram2197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2191_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2197_run box17503_13_gram2197_left_eq box17503_13_gram2197_right_eq box17503_13_gram2198_checked box17503_13_gram2201_checked

def box17503_13_gram2191 : Tree 11 := .split 2 0xa0818031 1 10 (187858038704699) box17503_13_gram2192 box17503_13_gram2197
private theorem box17503_13_gram2191_checked : box17503_13_gram2191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2190_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2191_run box17503_13_gram2191_left_eq box17503_13_gram2191_right_eq box17503_13_gram2192_checked box17503_13_gram2197_checked

private def box17503_13_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2190_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram2204_run0 : Option (Grid 11) := box17503_13_gram2204_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2204_run0_eq : (box17503_13_gram2190_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram2204_run0 := by decide +kernel

private theorem box17503_13_gram2204_run : box17503_13_gram2190_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram2204_run0 :=
  box17503_13_gram2204_run0_eq

private def box17503_13_gram2204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2204_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2204_left : Option (Grid 11) := box17503_13_gram2204_leftRows.map Grid.ofRows
private theorem box17503_13_gram2204_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2204_run0 0 0 1 10 (187858038704699) false = box17503_13_gram2204_left := by decide +kernel

private def box17503_13_gram2204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2204_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2204_right : Option (Grid 11) := box17503_13_gram2204_rightRows.map Grid.ofRows
private theorem box17503_13_gram2204_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2204_run0 0 0 1 10 (187858038704699) true = box17503_13_gram2204_right := by decide +kernel

private theorem box17503_13_gram2205_run : box17503_13_gram2204_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2204_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2204_left

private def box17503_13_gram2205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2204_left 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2205_left : Option (Grid 11) := box17503_13_gram2205_leftRows.map Grid.ofRows
private theorem box17503_13_gram2205_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2204_left 0 0 8 10 (-39324364909653) false = box17503_13_gram2205_left := by decide +kernel

private def box17503_13_gram2205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2204_left 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2205_right : Option (Grid 11) := box17503_13_gram2205_rightRows.map Grid.ofRows
private theorem box17503_13_gram2205_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2204_left 0 0 8 10 (-39324364909653) true = box17503_13_gram2205_right := by decide +kernel

private def box17503_13_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2205_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8))).map Grid.toRows)
private def box17503_13_gram2206_run0 : Option (Grid 11) := box17503_13_gram2206_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2206_run0_eq : (box17503_13_gram2205_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8)) = box17503_13_gram2206_run0 := by decide +kernel

private theorem box17503_13_gram2206_run : box17503_13_gram2205_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8) = box17503_13_gram2206_run0 :=
  box17503_13_gram2206_run0_eq

private def box17503_13_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2206_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2206_left : Option (Grid 11) := box17503_13_gram2206_leftRows.map Grid.ofRows
private theorem box17503_13_gram2206_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2206_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2206_left := by decide +kernel

private def box17503_13_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2206_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2206_right : Option (Grid 11) := box17503_13_gram2206_rightRows.map Grid.ofRows
private theorem box17503_13_gram2206_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2206_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2206_right := by decide +kernel

private def box17503_13_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2206_left.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a251904153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2207_run0 : Option (Grid 11) := box17503_13_gram2207_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2207_run0_eq : (box17503_13_gram2206_left.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a251904153a851a850a8918484a1a381a0818031)) = box17503_13_gram2207_run0 := by decide +kernel

private def box17503_13_gram2207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2207_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a2519041))).map Grid.toRows)
private def box17503_13_gram2207_run8 : Option (Grid 11) := box17503_13_gram2207_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2207_run8_eq : (box17503_13_gram2207_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a2519041)) = box17503_13_gram2207_run8 := by decide +kernel

private def box17503_13_gram2207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2207_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a0))).map Grid.toRows)
private def box17503_13_gram2207_run16 : Option (Grid 11) := box17503_13_gram2207_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2207_run16_eq : (box17503_13_gram2207_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a382a090a8a285a94382a0)) = box17503_13_gram2207_run16 := by decide +kernel

private def box17503_13_gram2207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2207_run16.bind (run row17503Orientation.signs 3 0x4098905292a8))).map Grid.toRows)
private def box17503_13_gram2207_run24 : Option (Grid 11) := box17503_13_gram2207_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2207_run24_eq : (box17503_13_gram2207_run16.bind (run row17503Orientation.signs 3 0x4098905292a8)) = box17503_13_gram2207_run24 := by decide +kernel

private theorem box17503_13_gram2207_run : box17503_13_gram2206_left.bind (run row17503Orientation.signs 27 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a251904153a851a850a8918484a1a381a0818031) = box17503_13_gram2207_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a251904153a851a850a8918484a1a381a0818031 box17503_13_gram2207_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a2519041 box17503_13_gram2207_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905292a8a285928595a382a090a8a285a94382a0 box17503_13_gram2207_run16_eq (box17503_13_gram2207_run24_eq)))

def box17503_13_gram2207 : Tree 11 := .close 27 0x4098905292a8a285928595a382a090a8a285a94382a093a8a943a981938143814081a251904153a851a850a8918484a1a381a0818031
private theorem box17503_13_gram2207_checked : box17503_13_gram2207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2206_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2207_run (by decide +kernel)

private def box17503_13_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2206_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a487a3718387a184a150a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2208_run0 : Option (Grid 11) := box17503_13_gram2208_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run0_eq : (box17503_13_gram2206_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a487a3718387a184a150a1a381a0818031)) = box17503_13_gram2208_run0 := by decide +kernel

private def box17503_13_gram2208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a4))).map Grid.toRows)
private def box17503_13_gram2208_run8 : Option (Grid 11) := box17503_13_gram2208_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run8_eq : (box17503_13_gram2208_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a4)) = box17503_13_gram2208_run8 := by decide +kernel

private def box17503_13_gram2208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a193814381))).map Grid.toRows)
private def box17503_13_gram2208_run16 : Option (Grid 11) := box17503_13_gram2208_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run16_eq : (box17503_13_gram2208_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a193814381)) = box17503_13_gram2208_run16 := by decide +kernel

private def box17503_13_gram2208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943))).map Grid.toRows)
private def box17503_13_gram2208_run24 : Option (Grid 11) := box17503_13_gram2208_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run24_eq : (box17503_13_gram2208_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943)) = box17503_13_gram2208_run24 := by decide +kernel

private def box17503_13_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a2859285))).map Grid.toRows)
private def box17503_13_gram2208_run32 : Option (Grid 11) := box17503_13_gram2208_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run32_eq : (box17503_13_gram2208_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a2859285)) = box17503_13_gram2208_run32 := by decide +kernel

private def box17503_13_gram2208_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295))).map Grid.toRows)
private def box17503_13_gram2208_run40 : Option (Grid 11) := box17503_13_gram2208_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run40_eq : (box17503_13_gram2208_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295)) = box17503_13_gram2208_run40 := by decide +kernel

private def box17503_13_gram2208_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2208_run40.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298))).map Grid.toRows)
private def box17503_13_gram2208_run48 : Option (Grid 11) := box17503_13_gram2208_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2208_run48_eq : (box17503_13_gram2208_run40.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298)) = box17503_13_gram2208_run48 := by decide +kernel

private theorem box17503_13_gram2208_run : box17503_13_gram2206_right.bind (run row17503Orientation.signs 54 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a487a3718387a184a150a1a381a0818031) = box17503_13_gram2208_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a487a3718387a184a150a1a381a0818031 box17503_13_gram2208_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a4 box17503_13_gram2208_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a193814381 box17503_13_gram2208_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943 box17503_13_gram2208_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a2859285 box17503_13_gram2208_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295 box17503_13_gram2208_run40_eq (box17503_13_gram2208_run48_eq))))))

def box17503_13_gram2208 : Tree 11 := .close 54 0x321032a921a993a892a8a298a285a943438182a0849093a8a2988295a285928591a4905282a095a8a28592859083a943a37182a095a8a2857183a943954382a093a853a8a94354a1938143814081a371a251a94191a851a850a891a487a3718387a184a150a1a381a0818031
private theorem box17503_13_gram2208_checked : box17503_13_gram2208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2206_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2208_run (by decide +kernel)

def box17503_13_gram2206 : Tree 11 := .split 4 0x51a454a151a451a8 1 8 (140125040652363) box17503_13_gram2207 box17503_13_gram2208
private theorem box17503_13_gram2206_checked : box17503_13_gram2206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2205_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2206_run box17503_13_gram2206_left_eq box17503_13_gram2206_right_eq box17503_13_gram2207_checked box17503_13_gram2208_checked

private def box17503_13_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2205_right.bind (run row17503Orientation.signs 6 0x50a151a454a151a495a851a8))).map Grid.toRows)
private def box17503_13_gram2209_run0 : Option (Grid 11) := box17503_13_gram2209_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2209_run0_eq : (box17503_13_gram2205_right.bind (run row17503Orientation.signs 6 0x50a151a454a151a495a851a8)) = box17503_13_gram2209_run0 := by decide +kernel

private theorem box17503_13_gram2209_run : box17503_13_gram2205_right.bind (run row17503Orientation.signs 6 0x50a151a454a151a495a851a8) = box17503_13_gram2209_run0 :=
  box17503_13_gram2209_run0_eq

private def box17503_13_gram2209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2209_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2209_left : Option (Grid 11) := box17503_13_gram2209_leftRows.map Grid.ofRows
private theorem box17503_13_gram2209_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2209_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2209_left := by decide +kernel

private def box17503_13_gram2209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2209_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2209_right : Option (Grid 11) := box17503_13_gram2209_rightRows.map Grid.ofRows
private theorem box17503_13_gram2209_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2209_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2209_right := by decide +kernel

private def box17503_13_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2209_left.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2210_run0 : Option (Grid 11) := box17503_13_gram2210_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2210_run0_eq : (box17503_13_gram2209_left.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a851a850a8918484a140a1a381a0818031)) = box17503_13_gram2210_run0 := by decide +kernel

private def box17503_13_gram2210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2210_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a8))).map Grid.toRows)
private def box17503_13_gram2210_run8 : Option (Grid 11) := box17503_13_gram2210_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2210_run8_eq : (box17503_13_gram2210_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a8)) = box17503_13_gram2210_run8 := by decide +kernel

private def box17503_13_gram2210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2210_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a9439543))).map Grid.toRows)
private def box17503_13_gram2210_run16 : Option (Grid 11) := box17503_13_gram2210_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2210_run16_eq : (box17503_13_gram2210_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a285928582a0a285a9439543)) = box17503_13_gram2210_run16 := by decide +kernel

private def box17503_13_gram2210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2210_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_13_gram2210_run24 : Option (Grid 11) := box17503_13_gram2210_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2210_run24_eq : (box17503_13_gram2210_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_13_gram2210_run24 := by decide +kernel

private theorem box17503_13_gram2210_run : box17503_13_gram2209_left.bind (run row17503Orientation.signs 25 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a851a850a8918484a140a1a381a0818031) = box17503_13_gram2210_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a851a850a8918484a140a1a381a0818031 box17503_13_gram2210_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a8 box17503_13_gram2210_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905292a8a285928582a0a285a9439543 box17503_13_gram2210_run16_eq (box17503_13_gram2210_run24_eq)))

def box17503_13_gram2210 : Tree 11 := .close 25 0x4098905292a8a285928582a0a285a943954354a1a98193814381904182a0a25053a851a850a8918484a140a1a381a0818031
private theorem box17503_13_gram2210_checked : box17503_13_gram2210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2209_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2210_run (by decide +kernel)

private def box17503_13_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2209_right.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a851a850a8918484a1a381a08150818031))).map Grid.toRows)
private def box17503_13_gram2211_run0 : Option (Grid 11) := box17503_13_gram2211_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2211_run0_eq : (box17503_13_gram2209_right.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a851a850a8918484a1a381a08150818031)) = box17503_13_gram2211_run0 := by decide +kernel

private def box17503_13_gram2211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2211_run0.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a8))).map Grid.toRows)
private def box17503_13_gram2211_run8 : Option (Grid 11) := box17503_13_gram2211_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2211_run8_eq : (box17503_13_gram2211_run0.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a8)) = box17503_13_gram2211_run8 := by decide +kernel

private def box17503_13_gram2211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2211_run8.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943))).map Grid.toRows)
private def box17503_13_gram2211_run16 : Option (Grid 11) := box17503_13_gram2211_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2211_run16_eq : (box17503_13_gram2211_run8.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943)) = box17503_13_gram2211_run16 := by decide +kernel

private def box17503_13_gram2211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2211_run16.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a285))).map Grid.toRows)
private def box17503_13_gram2211_run24 : Option (Grid 11) := box17503_13_gram2211_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2211_run24_eq : (box17503_13_gram2211_run16.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a285)) = box17503_13_gram2211_run24 := by decide +kernel

private def box17503_13_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2211_run24.bind (run row17503Orientation.signs 7 0x8094905250a14081a041849092a8))).map Grid.toRows)
private def box17503_13_gram2211_run32 : Option (Grid 11) := box17503_13_gram2211_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2211_run32_eq : (box17503_13_gram2211_run24.bind (run row17503Orientation.signs 7 0x8094905250a14081a041849092a8)) = box17503_13_gram2211_run32 := by decide +kernel

private theorem box17503_13_gram2211_run : box17503_13_gram2209_right.bind (run row17503Orientation.signs 39 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a851a850a8918484a1a381a08150818031) = box17503_13_gram2211_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a851a850a8918484a1a381a08150818031 box17503_13_gram2211_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a8 box17503_13_gram2211_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943 box17503_13_gram2211_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a285 box17503_13_gram2211_run24_eq (box17503_13_gram2211_run32_eq))))

def box17503_13_gram2211 : Tree 11 := .close 39 0x8094905250a14081a041849092a84098905282a092a8a285928582a0a28582a0a28595a3a94382a093a890a8a943a981938143814081a2519041215053a851a850a8918484a1a381a08150818031
private theorem box17503_13_gram2211_checked : box17503_13_gram2211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2209_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2211_run (by decide +kernel)

def box17503_13_gram2209 : Tree 11 := .split 6 0x50a151a454a151a495a851a8 1 8 (140125040652363) box17503_13_gram2210 box17503_13_gram2211
private theorem box17503_13_gram2209_checked : box17503_13_gram2209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2205_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2209_run box17503_13_gram2209_left_eq box17503_13_gram2209_right_eq box17503_13_gram2210_checked box17503_13_gram2211_checked

def box17503_13_gram2205 : Tree 11 := .split 0 0x0 8 10 (-39324364909653) box17503_13_gram2206 box17503_13_gram2209
private theorem box17503_13_gram2205_checked : box17503_13_gram2205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2204_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2205_run box17503_13_gram2205_left_eq box17503_13_gram2205_right_eq box17503_13_gram2206_checked box17503_13_gram2209_checked

private def box17503_13_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2204_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a487a354a1a37184a082a051a891a451a4718387a140a1a271a041a031))).map Grid.toRows)
private def box17503_13_gram2212_run0 : Option (Grid 11) := box17503_13_gram2212_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2212_run0_eq : (box17503_13_gram2204_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a487a354a1a37184a082a051a891a451a4718387a140a1a271a041a031)) = box17503_13_gram2212_run0 := by decide +kernel

private def box17503_13_gram2212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2212_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a487a354a1a37184a082a051a8))).map Grid.toRows)
private def box17503_13_gram2212_run8 : Option (Grid 11) := box17503_13_gram2212_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2212_run8_eq : (box17503_13_gram2212_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a487a354a1a37184a082a051a8)) = box17503_13_gram2212_run8 := by decide +kernel

private def box17503_13_gram2212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2212_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2212_run16 : Option (Grid 11) := box17503_13_gram2212_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2212_run16_eq : (box17503_13_gram2212_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_13_gram2212_run16 := by decide +kernel

private theorem box17503_13_gram2212_run : box17503_13_gram2204_right.bind (run row17503Orientation.signs 19 0x82a0a28582a0a28550a487a354a1a37184a082a051a891a451a4718387a140a1a271a041a031) = box17503_13_gram2212_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a0a28582a0a28550a487a354a1a37184a082a051a891a451a4718387a140a1a271a041a031 box17503_13_gram2212_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a0a28582a0a28550a487a354a1a37184a082a051a8 box17503_13_gram2212_run8_eq (box17503_13_gram2212_run16_eq))

private def box17503_13_gram2212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2212_run16 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2212_left : Option (Grid 11) := box17503_13_gram2212_leftRows.map Grid.ofRows
private theorem box17503_13_gram2212_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2212_run16 0 0 8 10 (-39324364909653) false = box17503_13_gram2212_left := by decide +kernel

private def box17503_13_gram2212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2212_run16 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2212_right : Option (Grid 11) := box17503_13_gram2212_rightRows.map Grid.ofRows
private theorem box17503_13_gram2212_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2212_run16 0 0 8 10 (-39324364909653) true = box17503_13_gram2212_right := by decide +kernel

private def box17503_13_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2212_left.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a851a850a8a28591a4718387a184a1a981))).map Grid.toRows)
private def box17503_13_gram2213_run0 : Option (Grid 11) := box17503_13_gram2213_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2213_run0_eq : (box17503_13_gram2212_left.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a851a850a8a28591a4718387a184a1a981)) = box17503_13_gram2213_run0 := by decide +kernel

private def box17503_13_gram2213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2213_run0.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a8))).map Grid.toRows)
private def box17503_13_gram2213_run8 : Option (Grid 11) := box17503_13_gram2213_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2213_run8_eq : (box17503_13_gram2213_run0.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a8)) = box17503_13_gram2213_run8 := by decide +kernel

private def box17503_13_gram2213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2213_run8.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a8))).map Grid.toRows)
private def box17503_13_gram2213_run16 : Option (Grid 11) := box17503_13_gram2213_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2213_run16_eq : (box17503_13_gram2213_run8.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a8)) = box17503_13_gram2213_run16 := by decide +kernel

private def box17503_13_gram2213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2213_run16.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a8))).map Grid.toRows)
private def box17503_13_gram2213_run24 : Option (Grid 11) := box17503_13_gram2213_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2213_run24_eq : (box17503_13_gram2213_run16.bind (run row17503Orientation.signs 8 0xa94343818490a980905292717251213032a997a8)) = box17503_13_gram2213_run24 := by decide +kernel

private def box17503_13_gram2213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2213_run24.bind (run row17503Orientation.signs 2 0xa9434381))).map Grid.toRows)
private def box17503_13_gram2213_run32 : Option (Grid 11) := box17503_13_gram2213_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2213_run32_eq : (box17503_13_gram2213_run24.bind (run row17503Orientation.signs 2 0xa9434381)) = box17503_13_gram2213_run32 := by decide +kernel

private theorem box17503_13_gram2213_run : box17503_13_gram2212_left.bind (run row17503Orientation.signs 34 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a851a850a8a28591a4718387a184a1a981) = box17503_13_gram2213_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a851a850a8a28591a4718387a184a1a981 box17503_13_gram2213_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a8 box17503_13_gram2213_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a8 box17503_13_gram2213_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa94343818490a980905292717251213032a997a8 box17503_13_gram2213_run24_eq (box17503_13_gram2213_run32_eq))))

def box17503_13_gram2213 : Tree 11 := .close 34 0xa94343818490a980905292717251213032a997a893a891a451a495a3a94332a075a893a853a8a94393814381a371a941904191a851a850a8a28591a4718387a184a1a981
private theorem box17503_13_gram2213_checked : box17503_13_gram2213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2212_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2213_run (by decide +kernel)

private def box17503_13_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2212_right.bind (run row17503Orientation.signs 8 0x725195a875a853a851a8a28591a487a3a981))).map Grid.toRows)
private def box17503_13_gram2214_run0 : Option (Grid 11) := box17503_13_gram2214_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2214_run0_eq : (box17503_13_gram2212_right.bind (run row17503Orientation.signs 8 0x725195a875a853a851a8a28591a487a3a981)) = box17503_13_gram2214_run0 := by decide +kernel

private def box17503_13_gram2214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2214_run0.bind (run row17503Orientation.signs 1 0x7251))).map Grid.toRows)
private def box17503_13_gram2214_run8 : Option (Grid 11) := box17503_13_gram2214_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2214_run8_eq : (box17503_13_gram2214_run0.bind (run row17503Orientation.signs 1 0x7251)) = box17503_13_gram2214_run8 := by decide +kernel

private theorem box17503_13_gram2214_run : box17503_13_gram2212_right.bind (run row17503Orientation.signs 9 0x725195a875a853a851a8a28591a487a3a981) = box17503_13_gram2214_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x725195a875a853a851a8a28591a487a3a981 box17503_13_gram2214_run0_eq (box17503_13_gram2214_run8_eq)

private def box17503_13_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2214_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2214_left : Option (Grid 11) := box17503_13_gram2214_leftRows.map Grid.ofRows
private theorem box17503_13_gram2214_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2214_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2214_left := by decide +kernel

private def box17503_13_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2214_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2214_right : Option (Grid 11) := box17503_13_gram2214_rightRows.map Grid.ofRows
private theorem box17503_13_gram2214_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2214_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2214_right := by decide +kernel

private def box17503_13_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2214_left.bind (run row17503Orientation.signs 8 0x409880949083905292a8a28595a392a3a94340a1a9819381438182a032a050a89184a08384a18031))).map Grid.toRows)
private def box17503_13_gram2215_run0 : Option (Grid 11) := box17503_13_gram2215_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2215_run0_eq : (box17503_13_gram2214_left.bind (run row17503Orientation.signs 8 0x409880949083905292a8a28595a392a3a94340a1a9819381438182a032a050a89184a08384a18031)) = box17503_13_gram2215_run0 := by decide +kernel

private def box17503_13_gram2215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2215_run0.bind (run row17503Orientation.signs 8 0x409880949083905292a8a28595a392a3a94340a1a9819381))).map Grid.toRows)
private def box17503_13_gram2215_run8 : Option (Grid 11) := box17503_13_gram2215_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2215_run8_eq : (box17503_13_gram2215_run0.bind (run row17503Orientation.signs 8 0x409880949083905292a8a28595a392a3a94340a1a9819381)) = box17503_13_gram2215_run8 := by decide +kernel

private def box17503_13_gram2215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2215_run8.bind (run row17503Orientation.signs 4 0x4098809490839052))).map Grid.toRows)
private def box17503_13_gram2215_run16 : Option (Grid 11) := box17503_13_gram2215_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2215_run16_eq : (box17503_13_gram2215_run8.bind (run row17503Orientation.signs 4 0x4098809490839052)) = box17503_13_gram2215_run16 := by decide +kernel

private theorem box17503_13_gram2215_run : box17503_13_gram2214_left.bind (run row17503Orientation.signs 20 0x409880949083905292a8a28595a392a3a94340a1a9819381438182a032a050a89184a08384a18031) = box17503_13_gram2215_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409880949083905292a8a28595a392a3a94340a1a9819381438182a032a050a89184a08384a18031 box17503_13_gram2215_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409880949083905292a8a28595a392a3a94340a1a9819381 box17503_13_gram2215_run8_eq (box17503_13_gram2215_run16_eq))

def box17503_13_gram2215 : Tree 11 := .close 20 0x409880949083905292a8a28595a392a3a94340a1a9819381438182a032a050a89184a08384a18031
private theorem box17503_13_gram2215_checked : box17503_13_gram2215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2214_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2215_run (by decide +kernel)

private def box17503_13_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2214_right.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a1837183708387a184a1a9814381a0818031))).map Grid.toRows)
private def box17503_13_gram2216_run0 : Option (Grid 11) := box17503_13_gram2216_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2216_run0_eq : (box17503_13_gram2214_right.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a1837183708387a184a1a9814381a0818031)) = box17503_13_gram2216_run0 := by decide +kernel

private def box17503_13_gram2216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2216_run0.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a183))).map Grid.toRows)
private def box17503_13_gram2216_run8 : Option (Grid 11) := box17503_13_gram2216_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2216_run8_eq : (box17503_13_gram2216_run0.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a183)) = box17503_13_gram2216_run8 := by decide +kernel

private def box17503_13_gram2216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2216_run8.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a02170))).map Grid.toRows)
private def box17503_13_gram2216_run16 : Option (Grid 11) := box17503_13_gram2216_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2216_run16_eq : (box17503_13_gram2216_run8.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a02170)) = box17503_13_gram2216_run16 := by decide +kernel

private def box17503_13_gram2216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2216_run16.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4))).map Grid.toRows)
private def box17503_13_gram2216_run24 : Option (Grid 11) := box17503_13_gram2216_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2216_run24_eq : (box17503_13_gram2216_run16.bind (run row17503Orientation.signs 8 0x7291927197212130321032a997a893a82197a28591a4)) = box17503_13_gram2216_run24 := by decide +kernel

private def box17503_13_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2216_run24.bind (run row17503Orientation.signs 3 0x729192719721))).map Grid.toRows)
private def box17503_13_gram2216_run32 : Option (Grid 11) := box17503_13_gram2216_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2216_run32_eq : (box17503_13_gram2216_run24.bind (run row17503Orientation.signs 3 0x729192719721)) = box17503_13_gram2216_run32 := by decide +kernel

private theorem box17503_13_gram2216_run : box17503_13_gram2214_right.bind (run row17503Orientation.signs 35 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a1837183708387a184a1a9814381a0818031) = box17503_13_gram2216_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a1837183708387a184a1a9814381a0818031 box17503_13_gram2216_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a183 box17503_13_gram2216_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a02170 box17503_13_gram2216_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x7291927197212130321032a997a893a82197a28591a4 box17503_13_gram2216_run24_eq (box17503_13_gram2216_run32_eq))))

def box17503_13_gram2216 : Tree 11 := .close 35 0x7291927197212130321032a997a893a82197a28591a4a943978193814381a371725182a0217075a891a851a870a891a451a454a3a1837183708387a184a1a9814381a0818031
private theorem box17503_13_gram2216_checked : box17503_13_gram2216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2214_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2216_run (by decide +kernel)

def box17503_13_gram2214 : Tree 11 := .split 9 0x725195a875a853a851a8a28591a487a3a981 1 8 (140125040652363) box17503_13_gram2215 box17503_13_gram2216
private theorem box17503_13_gram2214_checked : box17503_13_gram2214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2212_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2214_run box17503_13_gram2214_left_eq box17503_13_gram2214_right_eq box17503_13_gram2215_checked box17503_13_gram2216_checked

def box17503_13_gram2212 : Tree 11 := .split 19 0x82a0a28582a0a28550a487a354a1a37184a082a051a891a451a4718387a140a1a271a041a031 8 10 (-39324364909653) box17503_13_gram2213 box17503_13_gram2214
private theorem box17503_13_gram2212_checked : box17503_13_gram2212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2204_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2212_run box17503_13_gram2212_left_eq box17503_13_gram2212_right_eq box17503_13_gram2213_checked box17503_13_gram2214_checked

def box17503_13_gram2204 : Tree 11 := .split 1 0x8031 1 10 (187858038704699) box17503_13_gram2205 box17503_13_gram2212
private theorem box17503_13_gram2204_checked : box17503_13_gram2204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2190_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2204_run box17503_13_gram2204_left_eq box17503_13_gram2204_right_eq box17503_13_gram2205_checked box17503_13_gram2212_checked

def box17503_13_gram2190 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram2191 box17503_13_gram2204
theorem box17503_13_gram2190_checked : box17503_13_gram2190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2189_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2190_run box17503_13_gram2190_left_eq box17503_13_gram2190_right_eq box17503_13_gram2191_checked box17503_13_gram2204_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

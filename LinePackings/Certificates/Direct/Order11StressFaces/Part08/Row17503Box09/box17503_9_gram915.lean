module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram915_run : box17503_9_gram903_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram903_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram903_right

private def box17503_9_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram903_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram915_left : Option (Grid 11) := box17503_9_gram915_leftRows.map Grid.ofRows
private theorem box17503_9_gram915_left_eq : splitChild? row17503Orientation.signs box17503_9_gram903_right 0 0 1 8 (125347651575098) false = box17503_9_gram915_left := by decide +kernel

private def box17503_9_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram903_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram915_right : Option (Grid 11) := box17503_9_gram915_rightRows.map Grid.ofRows
private theorem box17503_9_gram915_right_eq : splitChild? row17503Orientation.signs box17503_9_gram903_right 0 0 1 8 (125347651575098) true = box17503_9_gram915_right := by decide +kernel

private def box17503_9_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram915_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_9_gram916_run0 : Option (Grid 11) := box17503_9_gram916_run0Rows.map Grid.ofRows
private theorem box17503_9_gram916_run0_eq : (box17503_9_gram915_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_9_gram916_run0 := by decide +kernel

private theorem box17503_9_gram916_run : box17503_9_gram915_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_9_gram916_run0 :=
  box17503_9_gram916_run0_eq

private def box17503_9_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram916_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram916_left : Option (Grid 11) := box17503_9_gram916_leftRows.map Grid.ofRows
private theorem box17503_9_gram916_left_eq : splitChild? row17503Orientation.signs box17503_9_gram916_run0 0 0 1 10 (160793880264098) false = box17503_9_gram916_left := by decide +kernel

private def box17503_9_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram916_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram916_right : Option (Grid 11) := box17503_9_gram916_rightRows.map Grid.ofRows
private theorem box17503_9_gram916_right_eq : splitChild? row17503Orientation.signs box17503_9_gram916_run0 0 0 1 10 (160793880264098) true = box17503_9_gram916_right := by decide +kernel

private def box17503_9_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram916_left.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_9_gram917_run0 : Option (Grid 11) := box17503_9_gram917_run0Rows.map Grid.ofRows
private theorem box17503_9_gram917_run0_eq : (box17503_9_gram916_left.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_9_gram917_run0 := by decide +kernel

private theorem box17503_9_gram917_run : box17503_9_gram916_left.bind (run row17503Orientation.signs 2 0x91a4a981) = box17503_9_gram917_run0 :=
  box17503_9_gram917_run0_eq

private def box17503_9_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram917_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram917_left : Option (Grid 11) := box17503_9_gram917_leftRows.map Grid.ofRows
private theorem box17503_9_gram917_left_eq : splitChild? row17503Orientation.signs box17503_9_gram917_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram917_left := by decide +kernel

private def box17503_9_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram917_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram917_right : Option (Grid 11) := box17503_9_gram917_rightRows.map Grid.ofRows
private theorem box17503_9_gram917_right_eq : splitChild? row17503Orientation.signs box17503_9_gram917_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram917_right := by decide +kernel

private def box17503_9_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram917_left.bind (run row17503Orientation.signs 5 0xa0414081903191a884a1))).map Grid.toRows)
private def box17503_9_gram918_run0 : Option (Grid 11) := box17503_9_gram918_run0Rows.map Grid.ofRows
private theorem box17503_9_gram918_run0_eq : (box17503_9_gram917_left.bind (run row17503Orientation.signs 5 0xa0414081903191a884a1)) = box17503_9_gram918_run0 := by decide +kernel

private theorem box17503_9_gram918_run : box17503_9_gram917_left.bind (run row17503Orientation.signs 5 0xa0414081903191a884a1) = box17503_9_gram918_run0 :=
  box17503_9_gram918_run0_eq

private def box17503_9_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram918_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram918_left : Option (Grid 11) := box17503_9_gram918_leftRows.map Grid.ofRows
private theorem box17503_9_gram918_left_eq : splitChild? row17503Orientation.signs box17503_9_gram918_run0 0 0 1 8 (113152862739230) false = box17503_9_gram918_left := by decide +kernel

private def box17503_9_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram918_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram918_right : Option (Grid 11) := box17503_9_gram918_rightRows.map Grid.ofRows
private theorem box17503_9_gram918_right_eq : splitChild? row17503Orientation.signs box17503_9_gram918_run0 0 0 1 8 (113152862739230) true = box17503_9_gram918_right := by decide +kernel

private def box17503_9_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram918_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a850a891a484a1a981a381a08190818031))).map Grid.toRows)
private def box17503_9_gram919_run0 : Option (Grid 11) := box17503_9_gram919_run0Rows.map Grid.ofRows
private theorem box17503_9_gram919_run0_eq : (box17503_9_gram918_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a850a891a484a1a981a381a08190818031)) = box17503_9_gram919_run0 := by decide +kernel

private def box17503_9_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram919_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a8))).map Grid.toRows)
private def box17503_9_gram919_run8 : Option (Grid 11) := box17503_9_gram919_run8Rows.map Grid.ofRows
private theorem box17503_9_gram919_run8_eq : (box17503_9_gram919_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a8)) = box17503_9_gram919_run8 := by decide +kernel

private def box17503_9_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram919_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a193814381))).map Grid.toRows)
private def box17503_9_gram919_run16 : Option (Grid 11) := box17503_9_gram919_run16Rows.map Grid.ofRows
private theorem box17503_9_gram919_run16_eq : (box17503_9_gram919_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a920a285928591a4a94395439062605254a192a193814381)) = box17503_9_gram919_run16 := by decide +kernel

private def box17503_9_gram919_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram919_run16.bind (run row17503Orientation.signs 7 0x90a2905292a1a920a285928591a4))).map Grid.toRows)
private def box17503_9_gram919_run24 : Option (Grid 11) := box17503_9_gram919_run24Rows.map Grid.ofRows
private theorem box17503_9_gram919_run24_eq : (box17503_9_gram919_run16.bind (run row17503Orientation.signs 7 0x90a2905292a1a920a285928591a4)) = box17503_9_gram919_run24 := by decide +kernel

private theorem box17503_9_gram919_run : box17503_9_gram918_left.bind (run row17503Orientation.signs 31 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a850a891a484a1a981a381a08190818031) = box17503_9_gram919_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a850a891a484a1a981a381a08190818031 box17503_9_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a8 box17503_9_gram919_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2905292a1a920a285928591a4a94395439062605254a192a193814381 box17503_9_gram919_run16_eq (box17503_9_gram919_run24_eq)))

def box17503_9_gram919 : Tree 11 := .close 31 0x90a2905292a1a920a285928591a4a94395439062605254a192a1938143819081a25182a0a980a250215053a851a850a891a484a1a981a381a08190818031
private theorem box17503_9_gram919_checked : box17503_9_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram918_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram919_run (by decide +kernel)

private def box17503_9_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram918_right.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a25053a891a850a8519884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram920_run0 : Option (Grid 11) := box17503_9_gram920_run0Rows.map Grid.ofRows
private theorem box17503_9_gram920_run0_eq : (box17503_9_gram918_right.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a25053a891a850a8519884a1a381a0818031)) = box17503_9_gram920_run0 := by decide +kernel

private def box17503_9_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram920_run0.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_9_gram920_run8 : Option (Grid 11) := box17503_9_gram920_run8Rows.map Grid.ofRows
private theorem box17503_9_gram920_run8_eq : (box17503_9_gram920_run0.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a250)) = box17503_9_gram920_run8 := by decide +kernel

private def box17503_9_gram920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram920_run8.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a285))).map Grid.toRows)
private def box17503_9_gram920_run16 : Option (Grid 11) := box17503_9_gram920_run16Rows.map Grid.ofRows
private theorem box17503_9_gram920_run16_eq : (box17503_9_gram920_run8.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a285)) = box17503_9_gram920_run16 := by decide +kernel

private def box17503_9_gram920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram920_run16.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a941918021303210))).map Grid.toRows)
private def box17503_9_gram920_run24 : Option (Grid 11) := box17503_9_gram920_run24Rows.map Grid.ofRows
private theorem box17503_9_gram920_run24_eq : (box17503_9_gram920_run16.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a941918021303210)) = box17503_9_gram920_run24 := by decide +kernel

private def box17503_9_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram920_run24.bind (run row17503Orientation.signs 1 0xa920))).map Grid.toRows)
private def box17503_9_gram920_run32 : Option (Grid 11) := box17503_9_gram920_run32Rows.map Grid.ofRows
private theorem box17503_9_gram920_run32_eq : (box17503_9_gram920_run24.bind (run row17503Orientation.signs 1 0xa920)) = box17503_9_gram920_run32 := by decide +kernel

private theorem box17503_9_gram920_run : box17503_9_gram918_right.bind (run row17503Orientation.signs 33 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a25053a891a850a8519884a1a381a0818031) = box17503_9_gram920_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a25053a891a850a8519884a1a381a0818031 box17503_9_gram920_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a250 box17503_9_gram920_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a285 box17503_9_gram920_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa92090a2a092905292a1a941918021303210 box17503_9_gram920_run24_eq (box17503_9_gram920_run32_eq))))

def box17503_9_gram920 : Tree 11 := .close 33 0xa92090a2a092905292a1a94191802130321032a9a285905292a1908182a021a0a28591a4a943954354a19381438182a0a25053a891a850a8519884a1a381a0818031
private theorem box17503_9_gram920_checked : box17503_9_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram918_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram920_run (by decide +kernel)

def box17503_9_gram918 : Tree 11 := .split 5 0xa0414081903191a884a1 1 8 (113152862739230) box17503_9_gram919 box17503_9_gram920
private theorem box17503_9_gram918_checked : box17503_9_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram918_run box17503_9_gram918_left_eq box17503_9_gram918_right_eq box17503_9_gram919_checked box17503_9_gram920_checked

private def box17503_9_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram917_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_9_gram921_run0 : Option (Grid 11) := box17503_9_gram921_run0Rows.map Grid.ofRows
private theorem box17503_9_gram921_run0_eq : (box17503_9_gram917_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_9_gram921_run0 := by decide +kernel

private theorem box17503_9_gram921_run : box17503_9_gram917_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_9_gram921_run0 :=
  box17503_9_gram921_run0_eq

private def box17503_9_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram921_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram921_left : Option (Grid 11) := box17503_9_gram921_leftRows.map Grid.ofRows
private theorem box17503_9_gram921_left_eq : splitChild? row17503Orientation.signs box17503_9_gram921_run0 0 0 1 8 (113152862739230) false = box17503_9_gram921_left := by decide +kernel

private def box17503_9_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram921_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram921_right : Option (Grid 11) := box17503_9_gram921_rightRows.map Grid.ofRows
private theorem box17503_9_gram921_right_eq : splitChild? row17503Orientation.signs box17503_9_gram921_run0 0 0 1 8 (113152862739230) true = box17503_9_gram921_right := by decide +kernel

private def box17503_9_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram921_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a25053a851a850a8918484a1a08140818031))).map Grid.toRows)
private def box17503_9_gram922_run0 : Option (Grid 11) := box17503_9_gram922_run0Rows.map Grid.ofRows
private theorem box17503_9_gram922_run0_eq : (box17503_9_gram921_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a25053a851a850a8918484a1a08140818031)) = box17503_9_gram922_run0 := by decide +kernel

private def box17503_9_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram922_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a250))).map Grid.toRows)
private def box17503_9_gram922_run8 : Option (Grid 11) := box17503_9_gram922_run8Rows.map Grid.ofRows
private theorem box17503_9_gram922_run8_eq : (box17503_9_gram922_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a250)) = box17503_9_gram922_run8 := by decide +kernel

private def box17503_9_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram922_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a285))).map Grid.toRows)
private def box17503_9_gram922_run16 : Option (Grid 11) := box17503_9_gram922_run16Rows.map Grid.ofRows
private theorem box17503_9_gram922_run16_eq : (box17503_9_gram922_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a285)) = box17503_9_gram922_run16 := by decide +kernel

private theorem box17503_9_gram922_run : box17503_9_gram921_left.bind (run row17503Orientation.signs 23 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a25053a851a850a8918484a1a08140818031) = box17503_9_gram922_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a25053a851a850a8918484a1a08140818031 box17503_9_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a250 box17503_9_gram922_run8_eq (box17503_9_gram922_run16_eq))

def box17503_9_gram922 : Tree 11 := .close 23 0x90a2a092905292a1908121a0a2859184954354a1a981438184a082a0a25053a851a850a8918484a1a08140818031
private theorem box17503_9_gram922_checked : box17503_9_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram922_run (by decide +kernel)

private def box17503_9_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram921_right.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram923_run0 : Option (Grid 11) := box17503_9_gram923_run0Rows.map Grid.ofRows
private theorem box17503_9_gram923_run0_eq : (box17503_9_gram921_right.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25053a891a851a850a884a1a381a0818031)) = box17503_9_gram923_run0 := by decide +kernel

private def box17503_9_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram923_run0.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250))).map Grid.toRows)
private def box17503_9_gram923_run8 : Option (Grid 11) := box17503_9_gram923_run8Rows.map Grid.ofRows
private theorem box17503_9_gram923_run8_eq : (box17503_9_gram923_run0.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250)) = box17503_9_gram923_run8 := by decide +kernel

private def box17503_9_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram923_run8.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4))).map Grid.toRows)
private def box17503_9_gram923_run16 : Option (Grid 11) := box17503_9_gram923_run16Rows.map Grid.ofRows
private theorem box17503_9_gram923_run16_eq : (box17503_9_gram923_run8.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4)) = box17503_9_gram923_run16 := by decide +kernel

private def box17503_9_gram923_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram923_run16.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_9_gram923_run24 : Option (Grid 11) := box17503_9_gram923_run24Rows.map Grid.ofRows
private theorem box17503_9_gram923_run24_eq : (box17503_9_gram923_run16.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_9_gram923_run24 := by decide +kernel

private theorem box17503_9_gram923_run : box17503_9_gram921_right.bind (run row17503Orientation.signs 27 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25053a891a851a850a884a1a381a0818031) = box17503_9_gram923_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25053a891a851a850a884a1a381a0818031 box17503_9_gram923_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250 box17503_9_gram923_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285a092905292a1908182a021a0a28591a4 box17503_9_gram923_run16_eq (box17503_9_gram923_run24_eq)))

def box17503_9_gram923 : Tree 11 := .close 27 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25053a891a851a850a884a1a381a0818031
private theorem box17503_9_gram923_checked : box17503_9_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram921_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram923_run (by decide +kernel)

def box17503_9_gram921 : Tree 11 := .split 3 0x9031938191a8 1 8 (113152862739230) box17503_9_gram922 box17503_9_gram923
private theorem box17503_9_gram921_checked : box17503_9_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram921_run box17503_9_gram921_left_eq box17503_9_gram921_right_eq box17503_9_gram922_checked box17503_9_gram923_checked

def box17503_9_gram917 : Tree 11 := .split 2 0x91a4a981 8 10 (-110497207829158) box17503_9_gram918 box17503_9_gram921
private theorem box17503_9_gram917_checked : box17503_9_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram916_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram917_run box17503_9_gram917_left_eq box17503_9_gram917_right_eq box17503_9_gram918_checked box17503_9_gram921_checked

private def box17503_9_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram916_right.bind (run row17503Orientation.signs 8 0x504354a143814081903153a891a851a891a484a1a981a381a031))).map Grid.toRows)
private def box17503_9_gram924_run0 : Option (Grid 11) := box17503_9_gram924_run0Rows.map Grid.ofRows
private theorem box17503_9_gram924_run0_eq : (box17503_9_gram916_right.bind (run row17503Orientation.signs 8 0x504354a143814081903153a891a851a891a484a1a981a381a031)) = box17503_9_gram924_run0 := by decide +kernel

private def box17503_9_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram924_run0.bind (run row17503Orientation.signs 5 0x504354a1438140819031))).map Grid.toRows)
private def box17503_9_gram924_run8 : Option (Grid 11) := box17503_9_gram924_run8Rows.map Grid.ofRows
private theorem box17503_9_gram924_run8_eq : (box17503_9_gram924_run0.bind (run row17503Orientation.signs 5 0x504354a1438140819031)) = box17503_9_gram924_run8 := by decide +kernel

private theorem box17503_9_gram924_run : box17503_9_gram916_right.bind (run row17503Orientation.signs 13 0x504354a143814081903153a891a851a891a484a1a981a381a031) = box17503_9_gram924_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x504354a143814081903153a891a851a891a484a1a981a381a031 box17503_9_gram924_run0_eq (box17503_9_gram924_run8_eq)

private def box17503_9_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram924_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram924_left : Option (Grid 11) := box17503_9_gram924_leftRows.map Grid.ofRows
private theorem box17503_9_gram924_left_eq : splitChild? row17503Orientation.signs box17503_9_gram924_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram924_left := by decide +kernel

private def box17503_9_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram924_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram924_right : Option (Grid 11) := box17503_9_gram924_rightRows.map Grid.ofRows
private theorem box17503_9_gram924_right_eq : splitChild? row17503Orientation.signs box17503_9_gram924_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram924_right := by decide +kernel

private def box17503_9_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram924_left.bind (run row17503Orientation.signs 5 0x605253a891a850a8a081))).map Grid.toRows)
private def box17503_9_gram925_run0 : Option (Grid 11) := box17503_9_gram925_run0Rows.map Grid.ofRows
private theorem box17503_9_gram925_run0_eq : (box17503_9_gram924_left.bind (run row17503Orientation.signs 5 0x605253a891a850a8a081)) = box17503_9_gram925_run0 := by decide +kernel

private theorem box17503_9_gram925_run : box17503_9_gram924_left.bind (run row17503Orientation.signs 5 0x605253a891a850a8a081) = box17503_9_gram925_run0 :=
  box17503_9_gram925_run0_eq

private def box17503_9_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram925_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram925_left : Option (Grid 11) := box17503_9_gram925_leftRows.map Grid.ofRows
private theorem box17503_9_gram925_left_eq : splitChild? row17503Orientation.signs box17503_9_gram925_run0 0 0 1 8 (113152862739230) false = box17503_9_gram925_left := by decide +kernel

private def box17503_9_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram925_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram925_right : Option (Grid 11) := box17503_9_gram925_rightRows.map Grid.ofRows
private theorem box17503_9_gram925_right_eq : splitChild? row17503Orientation.signs box17503_9_gram925_run0 0 0 1 8 (113152862739230) true = box17503_9_gram925_right := by decide +kernel

private def box17503_9_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram925_left.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a387a184a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram926_run0 : Option (Grid 11) := box17503_9_gram926_run0Rows.map Grid.ofRows
private theorem box17503_9_gram926_run0_eq : (box17503_9_gram925_left.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a387a184a140a1a981a3819381a0818031)) = box17503_9_gram926_run0 := by decide +kernel

private def box17503_9_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram926_run0.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a3))).map Grid.toRows)
private def box17503_9_gram926_run8 : Option (Grid 11) := box17503_9_gram926_run8Rows.map Grid.ofRows
private theorem box17503_9_gram926_run8_eq : (box17503_9_gram926_run0.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a3)) = box17503_9_gram926_run8 := by decide +kernel

private def box17503_9_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram926_run8.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a9436052938143819081))).map Grid.toRows)
private def box17503_9_gram926_run16 : Option (Grid 11) := box17503_9_gram926_run16Rows.map Grid.ofRows
private theorem box17503_9_gram926_run16_eq : (box17503_9_gram926_run8.bind (run row17503Orientation.signs 8 0x2096609490a2905292a164802130321032a9a28591a4a9436052938143819081)) = box17503_9_gram926_run16 := by decide +kernel

private def box17503_9_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram926_run16.bind (run row17503Orientation.signs 8 0x2096609490a2905292a1648021303210))).map Grid.toRows)
private def box17503_9_gram926_run24 : Option (Grid 11) := box17503_9_gram926_run24Rows.map Grid.ofRows
private theorem box17503_9_gram926_run24_eq : (box17503_9_gram926_run16.bind (run row17503Orientation.signs 8 0x2096609490a2905292a1648021303210)) = box17503_9_gram926_run24 := by decide +kernel

private theorem box17503_9_gram926_run : box17503_9_gram925_left.bind (run row17503Orientation.signs 32 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a387a184a140a1a981a3819381a0818031) = box17503_9_gram926_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a387a184a140a1a981a3819381a0818031 box17503_9_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a3 box17503_9_gram926_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x2096609490a2905292a164802130321032a9a28591a4a9436052938143819081 box17503_9_gram926_run16_eq (box17503_9_gram926_run24_eq)))

def box17503_9_gram926 : Tree 11 := .close 32 0x2096609490a2905292a164802130321032a9a28591a4a943605293814381908182a0a250215050a8519886a791a495a387a184a140a1a981a3819381a0818031
private theorem box17503_9_gram926_checked : box17503_9_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram926_run (by decide +kernel)

private def box17503_9_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram925_right.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_9_gram927_run0 : Option (Grid 11) := box17503_9_gram927_run0Rows.map Grid.ofRows
private theorem box17503_9_gram927_run0_eq : (box17503_9_gram925_right.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031)) = box17503_9_gram927_run0 := by decide +kernel

private def box17503_9_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram927_run0.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1))).map Grid.toRows)
private def box17503_9_gram927_run8 : Option (Grid 11) := box17503_9_gram927_run8Rows.map Grid.ofRows
private theorem box17503_9_gram927_run8_eq : (box17503_9_gram927_run0.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1)) = box17503_9_gram927_run8 := by decide +kernel

private def box17503_9_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram927_run8.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a8))).map Grid.toRows)
private def box17503_9_gram927_run16 : Option (Grid 11) := box17503_9_gram927_run16Rows.map Grid.ofRows
private theorem box17503_9_gram927_run16_eq : (box17503_9_gram927_run8.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a8)) = box17503_9_gram927_run16 := by decide +kernel

private def box17503_9_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram927_run16.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251))).map Grid.toRows)
private def box17503_9_gram927_run24 : Option (Grid 11) := box17503_9_gram927_run24Rows.map Grid.ofRows
private theorem box17503_9_gram927_run24_eq : (box17503_9_gram927_run16.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251)) = box17503_9_gram927_run24 := by decide +kernel

private def box17503_9_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram927_run24.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3))).map Grid.toRows)
private def box17503_9_gram927_run32 : Option (Grid 11) := box17503_9_gram927_run32Rows.map Grid.ofRows
private theorem box17503_9_gram927_run32_eq : (box17503_9_gram927_run24.bind (run row17503Orientation.signs 8 0x80525042408184908240429682a554a392a3)) = box17503_9_gram927_run32 := by decide +kernel

private def box17503_9_gram927_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram927_run32.bind (run row17503Orientation.signs 1 0x8052))).map Grid.toRows)
private def box17503_9_gram927_run40 : Option (Grid 11) := box17503_9_gram927_run40Rows.map Grid.ofRows
private theorem box17503_9_gram927_run40_eq : (box17503_9_gram927_run32.bind (run row17503Orientation.signs 1 0x8052)) = box17503_9_gram927_run40 := by decide +kernel

private theorem box17503_9_gram927_run : box17503_9_gram925_right.bind (run row17503Orientation.signs 41 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031) = box17503_9_gram927_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031 box17503_9_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1 box17503_9_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a8 box17503_9_gram927_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251 box17503_9_gram927_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x80525042408184908240429682a554a392a3 box17503_9_gram927_run32_eq (box17503_9_gram927_run40_eq)))))

def box17503_9_gram927 : Tree 11 := .close 41 0x80525042408184908240429682a554a392a3a2534253a9439381438190814081a251425184906480215053a891a851a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031
private theorem box17503_9_gram927_checked : box17503_9_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram927_run (by decide +kernel)

def box17503_9_gram925 : Tree 11 := .split 5 0x605253a891a850a8a081 1 8 (113152862739230) box17503_9_gram926 box17503_9_gram927
private theorem box17503_9_gram925_checked : box17503_9_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram924_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram925_run box17503_9_gram925_left_eq box17503_9_gram925_right_eq box17503_9_gram926_checked box17503_9_gram927_checked

private def box17503_9_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram924_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_9_gram928_run0 : Option (Grid 11) := box17503_9_gram928_run0Rows.map Grid.ofRows
private theorem box17503_9_gram928_run0_eq : (box17503_9_gram924_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_9_gram928_run0 := by decide +kernel

private theorem box17503_9_gram928_run : box17503_9_gram924_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_9_gram928_run0 :=
  box17503_9_gram928_run0_eq

private def box17503_9_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram928_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram928_left : Option (Grid 11) := box17503_9_gram928_leftRows.map Grid.ofRows
private theorem box17503_9_gram928_left_eq : splitChild? row17503Orientation.signs box17503_9_gram928_run0 0 0 1 8 (113152862739230) false = box17503_9_gram928_left := by decide +kernel

private def box17503_9_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram928_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram928_right : Option (Grid 11) := box17503_9_gram928_rightRows.map Grid.ofRows
private theorem box17503_9_gram928_right_eq : splitChild? row17503Orientation.signs box17503_9_gram928_run0 0 0 1 8 (113152862739230) true = box17503_9_gram928_right := by decide +kernel

private def box17503_9_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram928_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a25050a891a454a384a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram929_run0 : Option (Grid 11) := box17503_9_gram929_run0Rows.map Grid.ofRows
private theorem box17503_9_gram929_run0_eq : (box17503_9_gram928_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a25050a891a454a384a1a981a381a0818031)) = box17503_9_gram929_run0 := by decide +kernel

private def box17503_9_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram929_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a250))).map Grid.toRows)
private def box17503_9_gram929_run8 : Option (Grid 11) := box17503_9_gram929_run8Rows.map Grid.ofRows
private theorem box17503_9_gram929_run8_eq : (box17503_9_gram929_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a250)) = box17503_9_gram929_run8 := by decide +kernel

private def box17503_9_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram929_run8.bind (run row17503Orientation.signs 6 0x90a2905292a19081213032a9))).map Grid.toRows)
private def box17503_9_gram929_run16 : Option (Grid 11) := box17503_9_gram929_run16Rows.map Grid.ofRows
private theorem box17503_9_gram929_run16_eq : (box17503_9_gram929_run8.bind (run row17503Orientation.signs 6 0x90a2905292a19081213032a9)) = box17503_9_gram929_run16 := by decide +kernel

private theorem box17503_9_gram929_run : box17503_9_gram928_left.bind (run row17503Orientation.signs 22 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a25050a891a454a384a1a981a381a0818031) = box17503_9_gram929_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a25050a891a454a384a1a981a381a0818031 box17503_9_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a250 box17503_9_gram929_run8_eq (box17503_9_gram929_run16_eq))

def box17503_9_gram929 : Tree 11 := .close 22 0x90a2905292a19081213032a9a28591a4a94395439381438182a0a25050a891a454a384a1a981a381a0818031
private theorem box17503_9_gram929_checked : box17503_9_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram929_run (by decide +kernel)

private def box17503_9_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram928_right.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram930_run0 : Option (Grid 11) := box17503_9_gram930_run0Rows.map Grid.ofRows
private theorem box17503_9_gram930_run0_eq : (box17503_9_gram928_right.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031)) = box17503_9_gram930_run0 := by decide +kernel

private def box17503_9_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram930_run0.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3))).map Grid.toRows)
private def box17503_9_gram930_run8 : Option (Grid 11) := box17503_9_gram930_run8Rows.map Grid.ofRows
private theorem box17503_9_gram930_run8_eq : (box17503_9_gram930_run0.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3)) = box17503_9_gram930_run8 := by decide +kernel

private def box17503_9_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram930_run8.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0))).map Grid.toRows)
private def box17503_9_gram930_run16 : Option (Grid 11) := box17503_9_gram930_run16Rows.map Grid.ofRows
private theorem box17503_9_gram930_run16_eq : (box17503_9_gram930_run8.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0)) = box17503_9_gram930_run16 := by decide +kernel

private def box17503_9_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram930_run16.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a285))).map Grid.toRows)
private def box17503_9_gram930_run24 : Option (Grid 11) := box17503_9_gram930_run24Rows.map Grid.ofRows
private theorem box17503_9_gram930_run24_eq : (box17503_9_gram930_run16.bind (run row17503Orientation.signs 8 0x54323240429692a142a16480213032a9a285)) = box17503_9_gram930_run24 := by decide +kernel

private def box17503_9_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram930_run24.bind (run row17503Orientation.signs 1 0x5432))).map Grid.toRows)
private def box17503_9_gram930_run32 : Option (Grid 11) := box17503_9_gram930_run32Rows.map Grid.ofRows
private theorem box17503_9_gram930_run32_eq : (box17503_9_gram930_run24.bind (run row17503Orientation.signs 1 0x5432)) = box17503_9_gram930_run32 := by decide +kernel

private theorem box17503_9_gram930_run : box17503_9_gram928_right.bind (run row17503Orientation.signs 33 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031) = box17503_9_gram930_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031 box17503_9_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3 box17503_9_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0 box17503_9_gram930_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x54323240429692a142a16480213032a9a285 box17503_9_gram930_run24_eq (box17503_9_gram930_run32_eq))))

def box17503_9_gram930 : Tree 11 := .close 33 0x54323240429692a142a16480213032a9a28554a3a9436052938143814081425182a0a25053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031
private theorem box17503_9_gram930_checked : box17503_9_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram930_run (by decide +kernel)

def box17503_9_gram928 : Tree 11 := .split 1 0x91a8 1 8 (113152862739230) box17503_9_gram929 box17503_9_gram930
private theorem box17503_9_gram928_checked : box17503_9_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram924_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram928_run box17503_9_gram928_left_eq box17503_9_gram928_right_eq box17503_9_gram929_checked box17503_9_gram930_checked

def box17503_9_gram924 : Tree 11 := .split 13 0x504354a143814081903153a891a851a891a484a1a981a381a031 8 10 (-110497207829158) box17503_9_gram925 box17503_9_gram928
private theorem box17503_9_gram924_checked : box17503_9_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram916_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram924_run box17503_9_gram924_left_eq box17503_9_gram924_right_eq box17503_9_gram925_checked box17503_9_gram928_checked

def box17503_9_gram916 : Tree 11 := .split 2 0x93818031 1 10 (160793880264098) box17503_9_gram917 box17503_9_gram924
private theorem box17503_9_gram916_checked : box17503_9_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram915_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram916_run box17503_9_gram916_left_eq box17503_9_gram916_right_eq box17503_9_gram917_checked box17503_9_gram924_checked

private def box17503_9_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram915_right.bind (run row17503Orientation.signs 7 0x903191a851a891a49381a0818031))).map Grid.toRows)
private def box17503_9_gram931_run0 : Option (Grid 11) := box17503_9_gram931_run0Rows.map Grid.ofRows
private theorem box17503_9_gram931_run0_eq : (box17503_9_gram915_right.bind (run row17503Orientation.signs 7 0x903191a851a891a49381a0818031)) = box17503_9_gram931_run0 := by decide +kernel

private theorem box17503_9_gram931_run : box17503_9_gram915_right.bind (run row17503Orientation.signs 7 0x903191a851a891a49381a0818031) = box17503_9_gram931_run0 :=
  box17503_9_gram931_run0_eq

private def box17503_9_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram931_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram931_left : Option (Grid 11) := box17503_9_gram931_leftRows.map Grid.ofRows
private theorem box17503_9_gram931_left_eq : splitChild? row17503Orientation.signs box17503_9_gram931_run0 0 0 1 10 (160793880264098) false = box17503_9_gram931_left := by decide +kernel

private def box17503_9_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram931_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram931_right : Option (Grid 11) := box17503_9_gram931_rightRows.map Grid.ofRows
private theorem box17503_9_gram931_right_eq : splitChild? row17503Orientation.signs box17503_9_gram931_run0 0 0 1 10 (160793880264098) true = box17503_9_gram931_right := by decide +kernel

private def box17503_9_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram931_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a484a154a140a1a371a031))).map Grid.toRows)
private def box17503_9_gram932_run0 : Option (Grid 11) := box17503_9_gram932_run0Rows.map Grid.ofRows
private theorem box17503_9_gram932_run0_eq : (box17503_9_gram931_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a484a154a140a1a371a031)) = box17503_9_gram932_run0 := by decide +kernel

private def box17503_9_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram932_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_9_gram932_run8 : Option (Grid 11) := box17503_9_gram932_run8Rows.map Grid.ofRows
private theorem box17503_9_gram932_run8_eq : (box17503_9_gram932_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_9_gram932_run8 := by decide +kernel

private theorem box17503_9_gram932_run : box17503_9_gram931_left.bind (run row17503Orientation.signs 10 0x504354a1438153a851a484a154a140a1a371a031) = box17503_9_gram932_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a1438153a851a484a154a140a1a371a031 box17503_9_gram932_run0_eq (box17503_9_gram932_run8_eq)

private def box17503_9_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram932_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram932_left : Option (Grid 11) := box17503_9_gram932_leftRows.map Grid.ofRows
private theorem box17503_9_gram932_left_eq : splitChild? row17503Orientation.signs box17503_9_gram932_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram932_left := by decide +kernel

private def box17503_9_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram932_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram932_right : Option (Grid 11) := box17503_9_gram932_rightRows.map Grid.ofRows
private theorem box17503_9_gram932_right_eq : splitChild? row17503Orientation.signs box17503_9_gram932_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram932_right := by decide +kernel

private def box17503_9_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram932_left.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a891a850a891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_9_gram933_run0 : Option (Grid 11) := box17503_9_gram933_run0Rows.map Grid.ofRows
private theorem box17503_9_gram933_run0_eq : (box17503_9_gram932_left.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a891a850a891a4718387a184a1a981a081)) = box17503_9_gram933_run0 := by decide +kernel

private def box17503_9_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_run0.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a8))).map Grid.toRows)
private def box17503_9_gram933_run8 : Option (Grid 11) := box17503_9_gram933_run8Rows.map Grid.ofRows
private theorem box17503_9_gram933_run8_eq : (box17503_9_gram933_run0.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a8)) = box17503_9_gram933_run8 := by decide +kernel

private def box17503_9_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_run8.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8))).map Grid.toRows)
private def box17503_9_gram933_run16 : Option (Grid 11) := box17503_9_gram933_run16Rows.map Grid.ofRows
private theorem box17503_9_gram933_run16_eq : (box17503_9_gram933_run8.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8)) = box17503_9_gram933_run16 := by decide +kernel

private def box17503_9_gram933_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_run16.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671))).map Grid.toRows)
private def box17503_9_gram933_run24 : Option (Grid 11) := box17503_9_gram933_run24Rows.map Grid.ofRows
private theorem box17503_9_gram933_run24_eq : (box17503_9_gram933_run16.bind (run row17503Orientation.signs 8 0x619464808671619464808671619464808671)) = box17503_9_gram933_run24 := by decide +kernel

private def box17503_9_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_run24.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_9_gram933_run32 : Option (Grid 11) := box17503_9_gram933_run32Rows.map Grid.ofRows
private theorem box17503_9_gram933_run32_eq : (box17503_9_gram933_run24.bind (run row17503Orientation.signs 1 0x6194)) = box17503_9_gram933_run32 := by decide +kernel

private theorem box17503_9_gram933_run : box17503_9_gram932_left.bind (run row17503Orientation.signs 33 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a891a850a891a4718387a184a1a981a081) = box17503_9_gram933_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a891a850a891a4718387a184a1a981a081 box17503_9_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a8 box17503_9_gram933_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8 box17503_9_gram933_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x619464808671619464808671619464808671 box17503_9_gram933_run24_eq (box17503_9_gram933_run32_eq))))

private def box17503_9_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram933_run32 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram933_left : Option (Grid 11) := box17503_9_gram933_leftRows.map Grid.ofRows
private theorem box17503_9_gram933_left_eq : splitChild? row17503Orientation.signs box17503_9_gram933_run32 0 0 1 8 (137542440410966) false = box17503_9_gram933_left := by decide +kernel

private def box17503_9_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram933_run32 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram933_right : Option (Grid 11) := box17503_9_gram933_rightRows.map Grid.ofRows
private theorem box17503_9_gram933_right_eq : splitChild? row17503Orientation.signs box17503_9_gram933_run32 0 0 1 8 (137542440410966) true = box17503_9_gram933_right := by decide +kernel

private def box17503_9_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_left.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a8519884a184919381a0819081408186718031))).map Grid.toRows)
private def box17503_9_gram934_run0 : Option (Grid 11) := box17503_9_gram934_run0Rows.map Grid.ofRows
private theorem box17503_9_gram934_run0_eq : (box17503_9_gram933_left.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a8519884a184919381a0819081408186718031)) = box17503_9_gram934_run0 := by decide +kernel

private def box17503_9_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram934_run0.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a85198))).map Grid.toRows)
private def box17503_9_gram934_run8 : Option (Grid 11) := box17503_9_gram934_run8Rows.map Grid.ofRows
private theorem box17503_9_gram934_run8_eq : (box17503_9_gram934_run0.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a85198)) = box17503_9_gram934_run8 := by decide +kernel

private def box17503_9_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram934_run8.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a1))).map Grid.toRows)
private def box17503_9_gram934_run16 : Option (Grid 11) := box17503_9_gram934_run16Rows.map Grid.ofRows
private theorem box17503_9_gram934_run16_eq : (box17503_9_gram934_run8.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a1)) = box17503_9_gram934_run16 := by decide +kernel

private def box17503_9_gram934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram934_run16.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480))).map Grid.toRows)
private def box17503_9_gram934_run24 : Option (Grid 11) := box17503_9_gram934_run24Rows.map Grid.ofRows
private theorem box17503_9_gram934_run24_eq : (box17503_9_gram934_run16.bind (run row17503Orientation.signs 8 0x20966094608492a3a2539062605292a186716571a2516480)) = box17503_9_gram934_run24 := by decide +kernel

private def box17503_9_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram934_run24.bind (run row17503Orientation.signs 4 0x20966094608492a3))).map Grid.toRows)
private def box17503_9_gram934_run32 : Option (Grid 11) := box17503_9_gram934_run32Rows.map Grid.ofRows
private theorem box17503_9_gram934_run32_eq : (box17503_9_gram934_run24.bind (run row17503Orientation.signs 4 0x20966094608492a3)) = box17503_9_gram934_run32 := by decide +kernel

private theorem box17503_9_gram934_run : box17503_9_gram933_left.bind (run row17503Orientation.signs 36 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a8519884a184919381a0819081408186718031) = box17503_9_gram934_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a8519884a184919381a0819081408186718031 box17503_9_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a85198 box17503_9_gram934_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a1 box17503_9_gram934_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x20966094608492a3a2539062605292a186716571a2516480 box17503_9_gram934_run24_eq (box17503_9_gram934_run32_eq))))

def box17503_9_gram934 : Tree 11 := .close 36 0x20966094608492a3a2539062605292a186716571a2516480215061203210619460845043605275a154a14381408184906480215050a8519884a184919381a0819081408186718031
private theorem box17503_9_gram934_checked : box17503_9_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram934_run (by decide +kernel)

private def box17503_9_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram933_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a85198718384a18491a381a08186718031))).map Grid.toRows)
private def box17503_9_gram935_run0 : Option (Grid 11) := box17503_9_gram935_run0Rows.map Grid.ofRows
private theorem box17503_9_gram935_run0_eq : (box17503_9_gram933_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a85198718384a18491a381a08186718031)) = box17503_9_gram935_run0 := by decide +kernel

private def box17503_9_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram935_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a8))).map Grid.toRows)
private def box17503_9_gram935_run8 : Option (Grid 11) := box17503_9_gram935_run8Rows.map Grid.ofRows
private theorem box17503_9_gram935_run8_eq : (box17503_9_gram935_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a8)) = box17503_9_gram935_run8 := by decide +kernel

private def box17503_9_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram935_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251))).map Grid.toRows)
private def box17503_9_gram935_run16 : Option (Grid 11) := box17503_9_gram935_run16Rows.map Grid.ofRows
private theorem box17503_9_gram935_run16_eq : (box17503_9_gram935_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194a253605275a193816571a251)) = box17503_9_gram935_run16 := by decide +kernel

private def box17503_9_gram935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram935_run16.bind (run row17503Orientation.signs 6 0x7261725121306120321032a9))).map Grid.toRows)
private def box17503_9_gram935_run24 : Option (Grid 11) := box17503_9_gram935_run24Rows.map Grid.ofRows
private theorem box17503_9_gram935_run24_eq : (box17503_9_gram935_run16.bind (run row17503Orientation.signs 6 0x7261725121306120321032a9)) = box17503_9_gram935_run24 := by decide +kernel

private theorem box17503_9_gram935_run : box17503_9_gram933_right.bind (run row17503Orientation.signs 30 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a85198718384a18491a381a08186718031) = box17503_9_gram935_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a85198718384a18491a381a08186718031 box17503_9_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a8 box17503_9_gram935_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725121306120321032a951986194a253605275a193816571a251 box17503_9_gram935_run16_eq (box17503_9_gram935_run24_eq)))

def box17503_9_gram935 : Tree 11 := .close 30 0x7261725121306120321032a951986194a253605275a193816571a251a9416480215053a891a861a851a850a85198718384a18491a381a08186718031
private theorem box17503_9_gram935_checked : box17503_9_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram933_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram935_run (by decide +kernel)

def box17503_9_gram933 : Tree 11 := .split 33 0x619464808671619464808671619464808671619475a1849164a995a8a941612053a8519891a495a360529381a371a94175a891a850a891a4718387a184a1a981a081 1 8 (137542440410966) box17503_9_gram934 box17503_9_gram935
private theorem box17503_9_gram933_checked : box17503_9_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram933_run box17503_9_gram933_left_eq box17503_9_gram933_right_eq box17503_9_gram934_checked box17503_9_gram935_checked

private def box17503_9_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram932_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8))).map Grid.toRows)
private def box17503_9_gram936_run0 : Option (Grid 11) := box17503_9_gram936_run0Rows.map Grid.ofRows
private theorem box17503_9_gram936_run0_eq : (box17503_9_gram932_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8)) = box17503_9_gram936_run0 := by decide +kernel

private theorem box17503_9_gram936_run : box17503_9_gram932_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8) = box17503_9_gram936_run0 :=
  box17503_9_gram936_run0_eq

private def box17503_9_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram936_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram936_left : Option (Grid 11) := box17503_9_gram936_leftRows.map Grid.ofRows
private theorem box17503_9_gram936_left_eq : splitChild? row17503Orientation.signs box17503_9_gram936_run0 0 0 1 8 (137542440410966) false = box17503_9_gram936_left := by decide +kernel

private def box17503_9_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram936_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram936_right : Option (Grid 11) := box17503_9_gram936_rightRows.map Grid.ofRows
private theorem box17503_9_gram936_right_eq : splitChild? row17503Orientation.signs box17503_9_gram936_run0 0 0 1 8 (137542440410966) true = box17503_9_gram936_right := by decide +kernel

private def box17503_9_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram936_left.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a47083a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram937_run0 : Option (Grid 11) := box17503_9_gram937_run0Rows.map Grid.ofRows
private theorem box17503_9_gram937_run0_eq : (box17503_9_gram936_left.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a47083a94384a1a38193814381a0818031)) = box17503_9_gram937_run0 := by decide +kernel

private def box17503_9_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run0.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a4))).map Grid.toRows)
private def box17503_9_gram937_run8 : Option (Grid 11) := box17503_9_gram937_run8Rows.map Grid.ofRows
private theorem box17503_9_gram937_run8_eq : (box17503_9_gram937_run0.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a4)) = box17503_9_gram937_run8 := by decide +kernel

private def box17503_9_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run8.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381))).map Grid.toRows)
private def box17503_9_gram937_run16 : Option (Grid 11) := box17503_9_gram937_run16Rows.map Grid.ofRows
private theorem box17503_9_gram937_run16_eq : (box17503_9_gram937_run8.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381)) = box17503_9_gram937_run16 := by decide +kernel

private def box17503_9_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run16.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a063803210))).map Grid.toRows)
private def box17503_9_gram937_run24 : Option (Grid 11) := box17503_9_gram937_run24Rows.map Grid.ofRows
private theorem box17503_9_gram937_run24_eq : (box17503_9_gram937_run16.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a063803210)) = box17503_9_gram937_run24 := by decide +kernel

private def box17503_9_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run24.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285))).map Grid.toRows)
private def box17503_9_gram937_run32 : Option (Grid 11) := box17503_9_gram937_run32Rows.map Grid.ofRows
private theorem box17503_9_gram937_run32_eq : (box17503_9_gram937_run24.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285)) = box17503_9_gram937_run32 := by decide +kernel

private def box17503_9_gram937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run32.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592))).map Grid.toRows)
private def box17503_9_gram937_run40 : Option (Grid 11) := box17503_9_gram937_run40Rows.map Grid.ofRows
private theorem box17503_9_gram937_run40_eq : (box17503_9_gram937_run32.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592)) = box17503_9_gram937_run40 := by decide +kernel

private def box17503_9_gram937_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run40.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941))).map Grid.toRows)
private def box17503_9_gram937_run48 : Option (Grid 11) := box17503_9_gram937_run48Rows.map Grid.ofRows
private theorem box17503_9_gram937_run48_eq : (box17503_9_gram937_run40.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941)) = box17503_9_gram937_run48 := by decide +kernel

private def box17503_9_gram937_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run48.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a0926092))).map Grid.toRows)
private def box17503_9_gram937_run56 : Option (Grid 11) := box17503_9_gram937_run56Rows.map Grid.ofRows
private theorem box17503_9_gram937_run56_eq : (box17503_9_gram937_run48.bind (run row17503Orientation.signs 8 0x9310907670a4609460844093645390a286926592a0926092)) = box17503_9_gram937_run56 := by decide +kernel

private def box17503_9_gram937_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram937_run56.bind (run row17503Orientation.signs 4 0x9310907670a46094))).map Grid.toRows)
private def box17503_9_gram937_run64 : Option (Grid 11) := box17503_9_gram937_run64Rows.map Grid.ofRows
private theorem box17503_9_gram937_run64_eq : (box17503_9_gram937_run56.bind (run row17503Orientation.signs 4 0x9310907670a46094)) = box17503_9_gram937_run64 := by decide +kernel

private theorem box17503_9_gram937_run : box17503_9_gram936_left.bind (run row17503Orientation.signs 68 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a47083a94384a1a38193814381a0818031) = box17503_9_gram937_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a47083a94384a1a38193814381a0818031 box17503_9_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a4 box17503_9_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381 box17503_9_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a063803210 box17503_9_gram937_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285 box17503_9_gram937_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592 box17503_9_gram937_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941 box17503_9_gram937_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x9310907670a4609460844093645390a286926592a0926092 box17503_9_gram937_run56_eq (box17503_9_gram937_run64_eq))))))))

def box17503_9_gram937 : Tree 11 := .close 68 0x9310907670a4609460844093645390a286926592a09260929052605297a154a192a193814381a941849091802130321032a9519891a46592905292a19381a9419180213032a9a285a943905292a19381908182a06380321095a8a28591a4a9439543605293814381408182a0a250215053a851a850a891a47083a94384a1a38193814381a0818031
private theorem box17503_9_gram937_checked : box17503_9_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram937_run (by decide +kernel)

private def box17503_9_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram936_right.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a3718387a184a18491a981a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram938_run0 : Option (Grid 11) := box17503_9_gram938_run0Rows.map Grid.ofRows
private theorem box17503_9_gram938_run0_eq : (box17503_9_gram936_right.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a3718387a184a18491a981a3819381a0818031)) = box17503_9_gram938_run0 := by decide +kernel

private def box17503_9_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram938_run0.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a37183))).map Grid.toRows)
private def box17503_9_gram938_run8 : Option (Grid 11) := box17503_9_gram938_run8Rows.map Grid.ofRows
private theorem box17503_9_gram938_run8_eq : (box17503_9_gram938_run0.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a37183)) = box17503_9_gram938_run8 := by decide +kernel

private def box17503_9_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram938_run8.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a95198))).map Grid.toRows)
private def box17503_9_gram938_run16 : Option (Grid 11) := box17503_9_gram938_run16Rows.map Grid.ofRows
private theorem box17503_9_gram938_run16_eq : (box17503_9_gram938_run8.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a95198)) = box17503_9_gram938_run16 := by decide +kernel

private def box17503_9_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram938_run16.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8))).map Grid.toRows)
private def box17503_9_gram938_run24 : Option (Grid 11) := box17503_9_gram938_run24Rows.map Grid.ofRows
private theorem box17503_9_gram938_run24_eq : (box17503_9_gram938_run16.bind (run row17503Orientation.signs 8 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8)) = box17503_9_gram938_run24 := by decide +kernel

private def box17503_9_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram938_run24.bind (run row17503Orientation.signs 8 0x86106194608461526052849165718690648021506120619490526052))).map Grid.toRows)
private def box17503_9_gram938_run32 : Option (Grid 11) := box17503_9_gram938_run32Rows.map Grid.ofRows
private theorem box17503_9_gram938_run32_eq : (box17503_9_gram938_run24.bind (run row17503Orientation.signs 8 0x86106194608461526052849165718690648021506120619490526052)) = box17503_9_gram938_run32 := by decide +kernel

private def box17503_9_gram938_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram938_run32.bind (run row17503Orientation.signs 6 0x861061946084615260528491))).map Grid.toRows)
private def box17503_9_gram938_run40 : Option (Grid 11) := box17503_9_gram938_run40Rows.map Grid.ofRows
private theorem box17503_9_gram938_run40_eq : (box17503_9_gram938_run32.bind (run row17503Orientation.signs 6 0x861061946084615260528491)) = box17503_9_gram938_run40 := by decide +kernel

private theorem box17503_9_gram938_run : box17503_9_gram936_right.bind (run row17503Orientation.signs 46 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a3718387a184a18491a981a3819381a0818031) = box17503_9_gram938_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a3718387a184a18491a981a3819381a0818031 box17503_9_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a37183 box17503_9_gram938_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a95198 box17503_9_gram938_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8 box17503_9_gram938_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x86106194608461526052849165718690648021506120619490526052 box17503_9_gram938_run32_eq (box17503_9_gram938_run40_eq)))))

def box17503_9_gram938 : Tree 11 := .close 46 0x8610619460846152605284916571869064802150612061949052605275a192a1908186716571a251612095a8519891a4619475a16480215064a951986052a94195a891a850a886a795a3718387a184a18491a981a3819381a0818031
private theorem box17503_9_gram938_checked : box17503_9_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram936_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram938_run (by decide +kernel)

def box17503_9_gram936 : Tree 11 := .split 3 0x91a4a94191a8 1 8 (137542440410966) box17503_9_gram937 box17503_9_gram938
private theorem box17503_9_gram936_checked : box17503_9_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram932_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram936_run box17503_9_gram936_left_eq box17503_9_gram936_right_eq box17503_9_gram937_checked box17503_9_gram938_checked

def box17503_9_gram932 : Tree 11 := .split 10 0x504354a1438153a851a484a154a140a1a371a031 8 10 (-110497207829158) box17503_9_gram933 box17503_9_gram936
private theorem box17503_9_gram932_checked : box17503_9_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram931_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram932_run box17503_9_gram932_left_eq box17503_9_gram932_right_eq box17503_9_gram933_checked box17503_9_gram936_checked

private def box17503_9_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram931_right.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_9_gram939_run0 : Option (Grid 11) := box17503_9_gram939_run0Rows.map Grid.ofRows
private theorem box17503_9_gram939_run0_eq : (box17503_9_gram931_right.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4718387a184a140a1a981a081a371a031)) = box17503_9_gram939_run0 := by decide +kernel

private def box17503_9_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram939_run0.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4))).map Grid.toRows)
private def box17503_9_gram939_run8 : Option (Grid 11) := box17503_9_gram939_run8Rows.map Grid.ofRows
private theorem box17503_9_gram939_run8_eq : (box17503_9_gram939_run0.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4)) = box17503_9_gram939_run8 := by decide +kernel

private def box17503_9_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram939_run8.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a941))).map Grid.toRows)
private def box17503_9_gram939_run16 : Option (Grid 11) := box17503_9_gram939_run16Rows.map Grid.ofRows
private theorem box17503_9_gram939_run16_eq : (box17503_9_gram939_run8.bind (run row17503Orientation.signs 8 0x8671619464806052867161945043438164a954a3849193814381a941)) = box17503_9_gram939_run16 := by decide +kernel

private def box17503_9_gram939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram939_run16.bind (run row17503Orientation.signs 6 0x867161946480605286716194))).map Grid.toRows)
private def box17503_9_gram939_run24 : Option (Grid 11) := box17503_9_gram939_run24Rows.map Grid.ofRows
private theorem box17503_9_gram939_run24_eq : (box17503_9_gram939_run16.bind (run row17503Orientation.signs 6 0x867161946480605286716194)) = box17503_9_gram939_run24 := by decide +kernel

private theorem box17503_9_gram939_run : box17503_9_gram931_right.bind (run row17503Orientation.signs 30 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4718387a184a140a1a981a081a371a031) = box17503_9_gram939_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4718387a184a140a1a981a081a371a031 box17503_9_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4 box17503_9_gram939_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8671619464806052867161945043438164a954a3849193814381a941 box17503_9_gram939_run16_eq (box17503_9_gram939_run24_eq)))

private def box17503_9_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram939_run24 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram939_left : Option (Grid 11) := box17503_9_gram939_leftRows.map Grid.ofRows
private theorem box17503_9_gram939_left_eq : splitChild? row17503Orientation.signs box17503_9_gram939_run24 0 0 8 10 (-110497207829158) false = box17503_9_gram939_left := by decide +kernel

private def box17503_9_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram939_run24 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram939_right : Option (Grid 11) := box17503_9_gram939_rightRows.map Grid.ofRows
private theorem box17503_9_gram939_right_eq : splitChild? row17503Orientation.signs box17503_9_gram939_run24 0 0 8 10 (-110497207829158) true = box17503_9_gram939_right := by decide +kernel

private def box17503_9_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram939_left.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a46194608495a387a184a1a981a0816480))).map Grid.toRows)
private def box17503_9_gram940_run0 : Option (Grid 11) := box17503_9_gram940_run0Rows.map Grid.ofRows
private theorem box17503_9_gram940_run0_eq : (box17503_9_gram939_left.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a46194608495a387a184a1a981a0816480)) = box17503_9_gram940_run0 := by decide +kernel

private def box17503_9_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram940_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a4))).map Grid.toRows)
private def box17503_9_gram940_run8 : Option (Grid 11) := box17503_9_gram940_run8Rows.map Grid.ofRows
private theorem box17503_9_gram940_run8_eq : (box17503_9_gram940_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a4)) = box17503_9_gram940_run8 := by decide +kernel

private def box17503_9_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram940_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a8))).map Grid.toRows)
private def box17503_9_gram940_run16 : Option (Grid 11) := box17503_9_gram940_run16Rows.map Grid.ofRows
private theorem box17503_9_gram940_run16_eq : (box17503_9_gram940_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529381657192717251a9419031215097a8)) = box17503_9_gram940_run16 := by decide +kernel

private def box17503_9_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram940_run16.bind (run row17503Orientation.signs 4 0x931091a490626052))).map Grid.toRows)
private def box17503_9_gram940_run24 : Option (Grid 11) := box17503_9_gram940_run24Rows.map Grid.ofRows
private theorem box17503_9_gram940_run24_eq : (box17503_9_gram940_run16.bind (run row17503Orientation.signs 4 0x931091a490626052)) = box17503_9_gram940_run24 := by decide +kernel

private theorem box17503_9_gram940_run : box17503_9_gram939_left.bind (run row17503Orientation.signs 28 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a46194608495a387a184a1a981a0816480) = box17503_9_gram940_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a46194608495a387a184a1a981a0816480 box17503_9_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a4 box17503_9_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x931091a4906260529381657192717251a9419031215097a8 box17503_9_gram940_run16_eq (box17503_9_gram940_run24_eq)))

def box17503_9_gram940 : Tree 11 := .close 28 0x931091a4906260529381657192717251a9419031215097a875a893a891a861a851a850a8519891a46194608495a387a184a1a981a0816480
private theorem box17503_9_gram940_checked : box17503_9_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram939_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram940_run (by decide +kernel)

private def box17503_9_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram939_right.bind (run row17503Orientation.signs 8 0x6194648095a891a4867191a861946480))).map Grid.toRows)
private def box17503_9_gram941_run0 : Option (Grid 11) := box17503_9_gram941_run0Rows.map Grid.ofRows
private theorem box17503_9_gram941_run0_eq : (box17503_9_gram939_right.bind (run row17503Orientation.signs 8 0x6194648095a891a4867191a861946480)) = box17503_9_gram941_run0 := by decide +kernel

private theorem box17503_9_gram941_run : box17503_9_gram939_right.bind (run row17503Orientation.signs 8 0x6194648095a891a4867191a861946480) = box17503_9_gram941_run0 :=
  box17503_9_gram941_run0_eq

private def box17503_9_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram941_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram941_left : Option (Grid 11) := box17503_9_gram941_leftRows.map Grid.ofRows
private theorem box17503_9_gram941_left_eq : splitChild? row17503Orientation.signs box17503_9_gram941_run0 0 0 1 8 (137542440410966) false = box17503_9_gram941_left := by decide +kernel

private def box17503_9_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram941_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram941_right : Option (Grid 11) := box17503_9_gram941_rightRows.map Grid.ofRows
private theorem box17503_9_gram941_right_eq : splitChild? row17503Orientation.signs box17503_9_gram941_run0 0 0 1 8 (137542440410966) true = box17503_9_gram941_right := by decide +kernel

private def box17503_9_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram941_left.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084a94384a1849193814381a08186718031))).map Grid.toRows)
private def box17503_9_gram942_run0 : Option (Grid 11) := box17503_9_gram942_run0Rows.map Grid.ofRows
private theorem box17503_9_gram942_run0_eq : (box17503_9_gram941_left.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084a94384a1849193814381a08186718031)) = box17503_9_gram942_run0 := by decide +kernel

private def box17503_9_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram942_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084))).map Grid.toRows)
private def box17503_9_gram942_run8 : Option (Grid 11) := box17503_9_gram942_run8Rows.map Grid.ofRows
private theorem box17503_9_gram942_run8_eq : (box17503_9_gram942_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084)) = box17503_9_gram942_run8 := by decide +kernel

private def box17503_9_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram942_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081))).map Grid.toRows)
private def box17503_9_gram942_run16 : Option (Grid 11) := box17503_9_gram942_run16Rows.map Grid.ofRows
private theorem box17503_9_gram942_run16_eq : (box17503_9_gram942_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a143819081)) = box17503_9_gram942_run16 := by decide +kernel

private def box17503_9_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram942_run16.bind (run row17503Orientation.signs 1 0x8190))).map Grid.toRows)
private def box17503_9_gram942_run24 : Option (Grid 11) := box17503_9_gram942_run24Rows.map Grid.ofRows
private theorem box17503_9_gram942_run24_eq : (box17503_9_gram942_run16.bind (run row17503Orientation.signs 1 0x8190)) = box17503_9_gram942_run24 := by decide +kernel

private theorem box17503_9_gram942_run : box17503_9_gram941_left.bind (run row17503Orientation.signs 25 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084a94384a1849193814381a08186718031) = box17503_9_gram942_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084a94384a1849193814381a08186718031 box17503_9_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084 box17503_9_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8190918091a4a9439062605292a143819081 box17503_9_gram942_run16_eq (box17503_9_gram942_run24_eq)))

def box17503_9_gram942 : Tree 11 := .close 25 0x8190918091a4a9439062605292a143819081a2512150652051a850a8519891a46084a94384a1849193814381a08186718031
private theorem box17503_9_gram942_checked : box17503_9_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram941_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram942_run (by decide +kernel)

private def box17503_9_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram941_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198608487a184a18491a08186718031))).map Grid.toRows)
private def box17503_9_gram943_run0 : Option (Grid 11) := box17503_9_gram943_run0Rows.map Grid.ofRows
private theorem box17503_9_gram943_run0_eq : (box17503_9_gram941_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198608487a184a18491a08186718031)) = box17503_9_gram943_run0 := by decide +kernel

private def box17503_9_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram943_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram943_run8 : Option (Grid 11) := box17503_9_gram943_run8Rows.map Grid.ofRows
private theorem box17503_9_gram943_run8_eq : (box17503_9_gram943_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a8)) = box17503_9_gram943_run8 := by decide +kernel

private def box17503_9_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram943_run8.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_9_gram943_run16 : Option (Grid 11) := box17503_9_gram943_run16Rows.map Grid.ofRows
private theorem box17503_9_gram943_run16_eq : (box17503_9_gram943_run8.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_9_gram943_run16 := by decide +kernel

private theorem box17503_9_gram943_run : box17503_9_gram941_right.bind (run row17503Orientation.signs 18 0x90626052908192712150652097a891a851a850a85198608487a184a18491a08186718031) = box17503_9_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90626052908192712150652097a891a851a850a85198608487a184a18491a08186718031 box17503_9_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90626052908192712150652097a891a851a850a8 box17503_9_gram943_run8_eq (box17503_9_gram943_run16_eq))

def box17503_9_gram943 : Tree 11 := .close 18 0x90626052908192712150652097a891a851a850a85198608487a184a18491a08186718031
private theorem box17503_9_gram943_checked : box17503_9_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram941_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram943_run (by decide +kernel)

def box17503_9_gram941 : Tree 11 := .split 8 0x6194648095a891a4867191a861946480 1 8 (137542440410966) box17503_9_gram942 box17503_9_gram943
private theorem box17503_9_gram941_checked : box17503_9_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram939_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram941_run box17503_9_gram941_left_eq box17503_9_gram941_right_eq box17503_9_gram942_checked box17503_9_gram943_checked

def box17503_9_gram939 : Tree 11 := .split 30 0x8671619464806052867161945043438164a954a3849193814381a94153a891a495a3a371a94153a891a891a4718387a184a140a1a981a081a371a031 8 10 (-110497207829158) box17503_9_gram940 box17503_9_gram941
private theorem box17503_9_gram939_checked : box17503_9_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram931_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram939_run box17503_9_gram939_left_eq box17503_9_gram939_right_eq box17503_9_gram940_checked box17503_9_gram941_checked

def box17503_9_gram931 : Tree 11 := .split 7 0x903191a851a891a49381a0818031 1 10 (160793880264098) box17503_9_gram932 box17503_9_gram939
private theorem box17503_9_gram931_checked : box17503_9_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram915_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram931_run box17503_9_gram931_left_eq box17503_9_gram931_right_eq box17503_9_gram932_checked box17503_9_gram939_checked

def box17503_9_gram915 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram916 box17503_9_gram931
theorem box17503_9_gram915_checked : box17503_9_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram903_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram915_run box17503_9_gram915_left_eq box17503_9_gram915_right_eq box17503_9_gram916_checked box17503_9_gram931_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

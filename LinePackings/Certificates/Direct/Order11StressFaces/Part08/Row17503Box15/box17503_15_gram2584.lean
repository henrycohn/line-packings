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
private theorem box17503_15_gram2584_run : box17503_15_gram2583_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2583_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2583_left

private def box17503_15_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2584_left : Option (Grid 11) := box17503_15_gram2584_leftRows.map Grid.ofRows
private theorem box17503_15_gram2584_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_left 0 0 1 8 (129488755795221) false = box17503_15_gram2584_left := by decide +kernel

private def box17503_15_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2584_right : Option (Grid 11) := box17503_15_gram2584_rightRows.map Grid.ofRows
private theorem box17503_15_gram2584_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_left 0 0 1 8 (129488755795221) true = box17503_15_gram2584_right := by decide +kernel

private def box17503_15_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2584_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2585_run0 : Option (Grid 11) := box17503_15_gram2585_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2585_run0_eq : (box17503_15_gram2584_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2585_run0 := by decide +kernel

private theorem box17503_15_gram2585_run : box17503_15_gram2584_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2585_run0 :=
  box17503_15_gram2585_run0_eq

private def box17503_15_gram2585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2585_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram2585_left : Option (Grid 11) := box17503_15_gram2585_leftRows.map Grid.ofRows
private theorem box17503_15_gram2585_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2585_run0 0 0 1 10 (188816934543098) false = box17503_15_gram2585_left := by decide +kernel

private def box17503_15_gram2585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2585_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram2585_right : Option (Grid 11) := box17503_15_gram2585_rightRows.map Grid.ofRows
private theorem box17503_15_gram2585_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2585_run0 0 0 1 10 (188816934543098) true = box17503_15_gram2585_right := by decide +kernel

private def box17503_15_gram2586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2585_left.bind (run row17503Orientation.signs 8 0xa28551a482a0a28582a0a28582a0a285904182a0918484a140a1a081))).map Grid.toRows)
private def box17503_15_gram2586_run0 : Option (Grid 11) := box17503_15_gram2586_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2586_run0_eq : (box17503_15_gram2585_left.bind (run row17503Orientation.signs 8 0xa28551a482a0a28582a0a28582a0a285904182a0918484a140a1a081)) = box17503_15_gram2586_run0 := by decide +kernel

private def box17503_15_gram2586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2586_run0.bind (run row17503Orientation.signs 6 0xa28551a482a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2586_run8 : Option (Grid 11) := box17503_15_gram2586_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2586_run8_eq : (box17503_15_gram2586_run0.bind (run row17503Orientation.signs 6 0xa28551a482a0a28582a0a285)) = box17503_15_gram2586_run8 := by decide +kernel

private theorem box17503_15_gram2586_run : box17503_15_gram2585_left.bind (run row17503Orientation.signs 14 0xa28551a482a0a28582a0a28582a0a285904182a0918484a140a1a081) = box17503_15_gram2586_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28551a482a0a28582a0a28582a0a285904182a0918484a140a1a081 box17503_15_gram2586_run0_eq (box17503_15_gram2586_run8_eq)

private def box17503_15_gram2586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2586_run8 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2586_left : Option (Grid 11) := box17503_15_gram2586_leftRows.map Grid.ofRows
private theorem box17503_15_gram2586_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2586_run8 0 0 8 10 (-41473249224938) false = box17503_15_gram2586_left := by decide +kernel

private def box17503_15_gram2586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2586_run8 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2586_right : Option (Grid 11) := box17503_15_gram2586_rightRows.map Grid.ofRows
private theorem box17503_15_gram2586_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2586_run8 0 0 8 10 (-41473249224938) true = box17503_15_gram2586_right := by decide +kernel

private def box17503_15_gram2587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2586_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2587_run0 : Option (Grid 11) := box17503_15_gram2587_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2587_run0_eq : (box17503_15_gram2586_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2587_run0 := by decide +kernel

private theorem box17503_15_gram2587_run : box17503_15_gram2586_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram2587_run0 :=
  box17503_15_gram2587_run0_eq

private def box17503_15_gram2587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2587_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2587_left : Option (Grid 11) := box17503_15_gram2587_leftRows.map Grid.ofRows
private theorem box17503_15_gram2587_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2587_run0 0 0 1 8 (117554285930045) false = box17503_15_gram2587_left := by decide +kernel

private def box17503_15_gram2587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2587_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2587_right : Option (Grid 11) := box17503_15_gram2587_rightRows.map Grid.ofRows
private theorem box17503_15_gram2587_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2587_run0 0 0 1 8 (117554285930045) true = box17503_15_gram2587_right := by decide +kernel

private def box17503_15_gram2588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2587_left.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a032804310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2588_run0 : Option (Grid 11) := box17503_15_gram2588_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2588_run0_eq : (box17503_15_gram2587_left.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a032804310918484a140a1a381a0818031)) = box17503_15_gram2588_run0 := by decide +kernel

private def box17503_15_gram2588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2588_run0.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a0))).map Grid.toRows)
private def box17503_15_gram2588_run8 : Option (Grid 11) := box17503_15_gram2588_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2588_run8_eq : (box17503_15_gram2588_run0.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a0)) = box17503_15_gram2588_run8 := by decide +kernel

private def box17503_15_gram2588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2588_run8.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285))).map Grid.toRows)
private def box17503_15_gram2588_run16 : Option (Grid 11) := box17503_15_gram2588_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2588_run16_eq : (box17503_15_gram2588_run8.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8a285)) = box17503_15_gram2588_run16 := by decide +kernel

private theorem box17503_15_gram2588_run : box17503_15_gram2587_left.bind (run row17503Orientation.signs 24 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a032804310918484a140a1a381a0818031) = box17503_15_gram2588_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a032804310918484a140a1a381a0818031 box17503_15_gram2588_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a0 box17503_15_gram2588_run8_eq (box17503_15_gram2588_run16_eq))

def box17503_15_gram2588 : Tree 11 := .close 24 0x93213280213082a932a993a892a8a285918492a3a943a9819381438184a082a032804310918484a140a1a381a0818031
private theorem box17503_15_gram2588_checked : box17503_15_gram2588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2587_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2588_run (by decide +kernel)

private def box17503_15_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2587_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_15_gram2589_run0 : Option (Grid 11) := box17503_15_gram2589_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2589_run0_eq : (box17503_15_gram2587_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a1a3818031)) = box17503_15_gram2589_run0 := by decide +kernel

private def box17503_15_gram2589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2589_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_15_gram2589_run8 : Option (Grid 11) := box17503_15_gram2589_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2589_run8_eq : (box17503_15_gram2589_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381)) = box17503_15_gram2589_run8 := by decide +kernel

private def box17503_15_gram2589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2589_run8.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_15_gram2589_run16 : Option (Grid 11) := box17503_15_gram2589_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2589_run16_eq : (box17503_15_gram2589_run8.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_15_gram2589_run16 := by decide +kernel

private theorem box17503_15_gram2589_run : box17503_15_gram2587_right.bind (run row17503Orientation.signs 19 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a1a3818031) = box17503_15_gram2589_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a1a3818031 box17503_15_gram2589_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a8a2859285a943954354a1a98193814381 box17503_15_gram2589_run8_eq (box17503_15_gram2589_run16_eq))

def box17503_15_gram2589 : Tree 11 := .close 19 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a1a3818031
private theorem box17503_15_gram2589_checked : box17503_15_gram2589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2587_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2589_run (by decide +kernel)

def box17503_15_gram2587 : Tree 11 := .split 1 0xa285 1 8 (117554285930045) box17503_15_gram2588 box17503_15_gram2589
private theorem box17503_15_gram2587_checked : box17503_15_gram2587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2586_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2587_run box17503_15_gram2587_left_eq box17503_15_gram2587_right_eq box17503_15_gram2588_checked box17503_15_gram2589_checked

private def box17503_15_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2586_right.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a0431095a850a8a285908484a140a1a08182a0))).map Grid.toRows)
private def box17503_15_gram2590_run0 : Option (Grid 11) := box17503_15_gram2590_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2590_run0_eq : (box17503_15_gram2586_right.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a0431095a850a8a285908484a140a1a08182a0)) = box17503_15_gram2590_run0 := by decide +kernel

private def box17503_15_gram2590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2590_run0.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a04310))).map Grid.toRows)
private def box17503_15_gram2590_run8 : Option (Grid 11) := box17503_15_gram2590_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2590_run8_eq : (box17503_15_gram2590_run0.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a04310)) = box17503_15_gram2590_run8 := by decide +kernel

private def box17503_15_gram2590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2590_run8.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052))).map Grid.toRows)
private def box17503_15_gram2590_run16 : Option (Grid 11) := box17503_15_gram2590_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2590_run16_eq : (box17503_15_gram2590_run8.bind (run row17503Orientation.signs 8 0xa920905295a8a920905295a8a920905295a8a9209052)) = box17503_15_gram2590_run16 := by decide +kernel

private def box17503_15_gram2590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2590_run16.bind (run row17503Orientation.signs 3 0xa920905295a8))).map Grid.toRows)
private def box17503_15_gram2590_run24 : Option (Grid 11) := box17503_15_gram2590_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2590_run24_eq : (box17503_15_gram2590_run16.bind (run row17503Orientation.signs 3 0xa920905295a8)) = box17503_15_gram2590_run24 := by decide +kernel

private theorem box17503_15_gram2590_run : box17503_15_gram2586_right.bind (run row17503Orientation.signs 27 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a0431095a850a8a285908484a140a1a08182a0) = box17503_15_gram2590_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a0431095a850a8a285908484a140a1a08182a0 box17503_15_gram2590_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a04310 box17503_15_gram2590_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa920905295a8a920905295a8a920905295a8a9209052 box17503_15_gram2590_run16_eq (box17503_15_gram2590_run24_eq)))

private def box17503_15_gram2590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2590_run24 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2590_left : Option (Grid 11) := box17503_15_gram2590_leftRows.map Grid.ofRows
private theorem box17503_15_gram2590_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2590_run24 0 0 1 8 (117554285930045) false = box17503_15_gram2590_left := by decide +kernel

private def box17503_15_gram2590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2590_run24 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2590_right : Option (Grid 11) := box17503_15_gram2590_rightRows.map Grid.ofRows
private theorem box17503_15_gram2590_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2590_run24 0 0 1 8 (117554285930045) true = box17503_15_gram2590_right := by decide +kernel

private def box17503_15_gram2591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2590_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a8a943a3819381a081a94180319180))).map Grid.toRows)
private def box17503_15_gram2591_run0 : Option (Grid 11) := box17503_15_gram2591_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2591_run0_eq : (box17503_15_gram2590_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a8a943a3819381a081a94180319180)) = box17503_15_gram2591_run0 := by decide +kernel

private def box17503_15_gram2591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2591_run0.bind (run row17503Orientation.signs 4 0x9052958092a890a8))).map Grid.toRows)
private def box17503_15_gram2591_run8 : Option (Grid 11) := box17503_15_gram2591_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2591_run8_eq : (box17503_15_gram2591_run0.bind (run row17503Orientation.signs 4 0x9052958092a890a8)) = box17503_15_gram2591_run8 := by decide +kernel

private theorem box17503_15_gram2591_run : box17503_15_gram2590_left.bind (run row17503Orientation.signs 12 0x9052958092a890a850a8a943a3819381a081a94180319180) = box17503_15_gram2591_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9052958092a890a850a8a943a3819381a081a94180319180 box17503_15_gram2591_run0_eq (box17503_15_gram2591_run8_eq)

def box17503_15_gram2591 : Tree 11 := .close 12 0x9052958092a890a850a8a943a3819381a081a94180319180
private theorem box17503_15_gram2591_checked : box17503_15_gram2591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2590_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2591_run (by decide +kernel)

private def box17503_15_gram2592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2590_right.bind (run row17503Orientation.signs 8 0x90a2a09290529081a94195809180a92092a890a891a4a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2592_run0 : Option (Grid 11) := box17503_15_gram2592_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2592_run0_eq : (box17503_15_gram2590_right.bind (run row17503Orientation.signs 8 0x90a2a09290529081a94195809180a92092a890a891a4a943a981a38193814381a0818031)) = box17503_15_gram2592_run0 := by decide +kernel

private def box17503_15_gram2592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2592_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529081a94195809180a92092a890a8))).map Grid.toRows)
private def box17503_15_gram2592_run8 : Option (Grid 11) := box17503_15_gram2592_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2592_run8_eq : (box17503_15_gram2592_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529081a94195809180a92092a890a8)) = box17503_15_gram2592_run8 := by decide +kernel

private def box17503_15_gram2592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2592_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_15_gram2592_run16 : Option (Grid 11) := box17503_15_gram2592_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2592_run16_eq : (box17503_15_gram2592_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_15_gram2592_run16 := by decide +kernel

private theorem box17503_15_gram2592_run : box17503_15_gram2590_right.bind (run row17503Orientation.signs 18 0x90a2a09290529081a94195809180a92092a890a891a4a943a981a38193814381a0818031) = box17503_15_gram2592_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a09290529081a94195809180a92092a890a891a4a943a981a38193814381a0818031 box17503_15_gram2592_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a09290529081a94195809180a92092a890a8 box17503_15_gram2592_run8_eq (box17503_15_gram2592_run16_eq))

def box17503_15_gram2592 : Tree 11 := .close 18 0x90a2a09290529081a94195809180a92092a890a891a4a943a981a38193814381a0818031
private theorem box17503_15_gram2592_checked : box17503_15_gram2592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2590_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2592_run (by decide +kernel)

def box17503_15_gram2590 : Tree 11 := .split 27 0xa920905295a8a920905295a8a920905295a8a9209052928595809081a285918484a082a0431095a850a8a285908484a140a1a08182a0 1 8 (117554285930045) box17503_15_gram2591 box17503_15_gram2592
private theorem box17503_15_gram2590_checked : box17503_15_gram2590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2586_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2590_run box17503_15_gram2590_left_eq box17503_15_gram2590_right_eq box17503_15_gram2591_checked box17503_15_gram2592_checked

def box17503_15_gram2586 : Tree 11 := .split 14 0xa28551a482a0a28582a0a28582a0a285904182a0918484a140a1a081 8 10 (-41473249224938) box17503_15_gram2587 box17503_15_gram2590
private theorem box17503_15_gram2586_checked : box17503_15_gram2586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2585_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2586_run box17503_15_gram2586_left_eq box17503_15_gram2586_right_eq box17503_15_gram2587_checked box17503_15_gram2590_checked

private def box17503_15_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2585_right.bind (run row17503Orientation.signs 8 0x51a482a0a285438184a082a050a487a343a140a1a271a341a041a031))).map Grid.toRows)
private def box17503_15_gram2593_run0 : Option (Grid 11) := box17503_15_gram2593_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2593_run0_eq : (box17503_15_gram2585_right.bind (run row17503Orientation.signs 8 0x51a482a0a285438184a082a050a487a343a140a1a271a341a041a031)) = box17503_15_gram2593_run0 := by decide +kernel

private def box17503_15_gram2593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2593_run0.bind (run row17503Orientation.signs 6 0x51a482a0a285438184a082a0))).map Grid.toRows)
private def box17503_15_gram2593_run8 : Option (Grid 11) := box17503_15_gram2593_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2593_run8_eq : (box17503_15_gram2593_run0.bind (run row17503Orientation.signs 6 0x51a482a0a285438184a082a0)) = box17503_15_gram2593_run8 := by decide +kernel

private theorem box17503_15_gram2593_run : box17503_15_gram2585_right.bind (run row17503Orientation.signs 14 0x51a482a0a285438184a082a050a487a343a140a1a271a341a041a031) = box17503_15_gram2593_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a482a0a285438184a082a050a487a343a140a1a271a341a041a031 box17503_15_gram2593_run0_eq (box17503_15_gram2593_run8_eq)

private def box17503_15_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2593_run8 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2593_left : Option (Grid 11) := box17503_15_gram2593_leftRows.map Grid.ofRows
private theorem box17503_15_gram2593_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2593_run8 0 0 8 10 (-41473249224938) false = box17503_15_gram2593_left := by decide +kernel

private def box17503_15_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2593_run8 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2593_right : Option (Grid 11) := box17503_15_gram2593_rightRows.map Grid.ofRows
private theorem box17503_15_gram2593_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2593_run8 0 0 8 10 (-41473249224938) true = box17503_15_gram2593_right := by decide +kernel

private def box17503_15_gram2594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2593_left.bind (run row17503Orientation.signs 8 0x91a454a3a98175a853a891a4605254a1a981a37195a851a850a8a28591a4718387a1))).map Grid.toRows)
private def box17503_15_gram2594_run0 : Option (Grid 11) := box17503_15_gram2594_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2594_run0_eq : (box17503_15_gram2593_left.bind (run row17503Orientation.signs 8 0x91a454a3a98175a853a891a4605254a1a981a37195a851a850a8a28591a4718387a1)) = box17503_15_gram2594_run0 := by decide +kernel

private def box17503_15_gram2594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2594_run0.bind (run row17503Orientation.signs 8 0x91a454a3a98175a853a891a4605254a1a981))).map Grid.toRows)
private def box17503_15_gram2594_run8 : Option (Grid 11) := box17503_15_gram2594_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2594_run8_eq : (box17503_15_gram2594_run0.bind (run row17503Orientation.signs 8 0x91a454a3a98175a853a891a4605254a1a981)) = box17503_15_gram2594_run8 := by decide +kernel

private def box17503_15_gram2594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2594_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram2594_run16 : Option (Grid 11) := box17503_15_gram2594_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2594_run16_eq : (box17503_15_gram2594_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram2594_run16 := by decide +kernel

private theorem box17503_15_gram2594_run : box17503_15_gram2593_left.bind (run row17503Orientation.signs 17 0x91a454a3a98175a853a891a4605254a1a981a37195a851a850a8a28591a4718387a1) = box17503_15_gram2594_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a454a3a98175a853a891a4605254a1a981a37195a851a850a8a28591a4718387a1 box17503_15_gram2594_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a454a3a98175a853a891a4605254a1a981 box17503_15_gram2594_run8_eq (box17503_15_gram2594_run16_eq))

private def box17503_15_gram2594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2594_run16 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2594_left : Option (Grid 11) := box17503_15_gram2594_leftRows.map Grid.ofRows
private theorem box17503_15_gram2594_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2594_run16 0 0 1 8 (117554285930045) false = box17503_15_gram2594_left := by decide +kernel

private def box17503_15_gram2594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2594_run16 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2594_right : Option (Grid 11) := box17503_15_gram2594_rightRows.map Grid.ofRows
private theorem box17503_15_gram2594_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2594_run16 0 0 1 8 (117554285930045) true = box17503_15_gram2594_right := by decide +kernel

private def box17503_15_gram2595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2594_left.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a872859184954384a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2595_run0 : Option (Grid 11) := box17503_15_gram2595_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2595_run0_eq : (box17503_15_gram2594_left.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a872859184954384a140a19781a38193814381a0818031)) = box17503_15_gram2595_run0 := by decide +kernel

private def box17503_15_gram2595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2595_run0.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a8728591849543))).map Grid.toRows)
private def box17503_15_gram2595_run8 : Option (Grid 11) := box17503_15_gram2595_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2595_run8_eq : (box17503_15_gram2595_run0.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a8728591849543)) = box17503_15_gram2595_run8 := by decide +kernel

private def box17503_15_gram2595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2595_run8.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a0))).map Grid.toRows)
private def box17503_15_gram2595_run16 : Option (Grid 11) := box17503_15_gram2595_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2595_run16_eq : (box17503_15_gram2595_run8.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a0)) = box17503_15_gram2595_run16 := by decide +kernel

private def box17503_15_gram2595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2595_run16.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184))).map Grid.toRows)
private def box17503_15_gram2595_run24 : Option (Grid 11) := box17503_15_gram2595_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2595_run24_eq : (box17503_15_gram2595_run16.bind (run row17503Orientation.signs 8 0x8032829132919231932132809180213032a993a890a8a2859184)) = box17503_15_gram2595_run24 := by decide +kernel

private def box17503_15_gram2595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2595_run24.bind (run row17503Orientation.signs 5 0x80328291329192319321))).map Grid.toRows)
private def box17503_15_gram2595_run32 : Option (Grid 11) := box17503_15_gram2595_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2595_run32_eq : (box17503_15_gram2595_run24.bind (run row17503Orientation.signs 5 0x80328291329192319321)) = box17503_15_gram2595_run32 := by decide +kernel

private theorem box17503_15_gram2595_run : box17503_15_gram2594_left.bind (run row17503Orientation.signs 37 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a872859184954384a140a19781a38193814381a0818031) = box17503_15_gram2595_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a872859184954384a140a19781a38193814381a0818031 box17503_15_gram2595_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a8728591849543 box17503_15_gram2595_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a0 box17503_15_gram2595_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8032829132919231932132809180213032a993a890a8a2859184 box17503_15_gram2595_run24_eq (box17503_15_gram2595_run32_eq))))

def box17503_15_gram2595 : Tree 11 := .close 37 0x8032829132919231932132809180213032a993a890a8a2859184a9439052a981938143819271904184a082a032a021a0431050a872859184954384a140a19781a38193814381a0818031
private theorem box17503_15_gram2595_checked : box17503_15_gram2595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2594_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2595_run (by decide +kernel)

private def box17503_15_gram2596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2594_right.bind (run row17503Orientation.signs 8 0xa142213032a993a84296a285928595a3a943a98193814381a37182a06480328086a79184718387a184a18031))).map Grid.toRows)
private def box17503_15_gram2596_run0 : Option (Grid 11) := box17503_15_gram2596_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2596_run0_eq : (box17503_15_gram2594_right.bind (run row17503Orientation.signs 8 0xa142213032a993a84296a285928595a3a943a98193814381a37182a06480328086a79184718387a184a18031)) = box17503_15_gram2596_run0 := by decide +kernel

private def box17503_15_gram2596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2596_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a84296a285928595a3a943a98193814381a37182a0))).map Grid.toRows)
private def box17503_15_gram2596_run8 : Option (Grid 11) := box17503_15_gram2596_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2596_run8_eq : (box17503_15_gram2596_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a84296a285928595a3a943a98193814381a37182a0)) = box17503_15_gram2596_run8 := by decide +kernel

private def box17503_15_gram2596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2596_run8.bind (run row17503Orientation.signs 6 0xa142213032a993a84296a285))).map Grid.toRows)
private def box17503_15_gram2596_run16 : Option (Grid 11) := box17503_15_gram2596_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2596_run16_eq : (box17503_15_gram2596_run8.bind (run row17503Orientation.signs 6 0xa142213032a993a84296a285)) = box17503_15_gram2596_run16 := by decide +kernel

private theorem box17503_15_gram2596_run : box17503_15_gram2594_right.bind (run row17503Orientation.signs 22 0xa142213032a993a84296a285928595a3a943a98193814381a37182a06480328086a79184718387a184a18031) = box17503_15_gram2596_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa142213032a993a84296a285928595a3a943a98193814381a37182a06480328086a79184718387a184a18031 box17503_15_gram2596_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa142213032a993a84296a285928595a3a943a98193814381a37182a0 box17503_15_gram2596_run8_eq (box17503_15_gram2596_run16_eq))

def box17503_15_gram2596 : Tree 11 := .close 22 0xa142213032a993a84296a285928595a3a943a98193814381a37182a06480328086a79184718387a184a18031
private theorem box17503_15_gram2596_checked : box17503_15_gram2596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2594_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2596_run (by decide +kernel)

def box17503_15_gram2594 : Tree 11 := .split 17 0x91a454a3a98175a853a891a4605254a1a981a37195a851a850a8a28591a4718387a1 1 8 (117554285930045) box17503_15_gram2595 box17503_15_gram2596
private theorem box17503_15_gram2594_checked : box17503_15_gram2594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2593_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2594_run box17503_15_gram2594_left_eq box17503_15_gram2594_right_eq box17503_15_gram2595_checked box17503_15_gram2596_checked

private def box17503_15_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2593_right.bind (run row17503Orientation.signs 8 0xa98090819084904153a8a285918484a082a0431095a8a28540a1a081))).map Grid.toRows)
private def box17503_15_gram2597_run0 : Option (Grid 11) := box17503_15_gram2597_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2597_run0_eq : (box17503_15_gram2593_right.bind (run row17503Orientation.signs 8 0xa98090819084904153a8a285918484a082a0431095a8a28540a1a081)) = box17503_15_gram2597_run0 := by decide +kernel

private def box17503_15_gram2597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2597_run0.bind (run row17503Orientation.signs 6 0xa98090819084904153a8a285))).map Grid.toRows)
private def box17503_15_gram2597_run8 : Option (Grid 11) := box17503_15_gram2597_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2597_run8_eq : (box17503_15_gram2597_run0.bind (run row17503Orientation.signs 6 0xa98090819084904153a8a285)) = box17503_15_gram2597_run8 := by decide +kernel

private theorem box17503_15_gram2597_run : box17503_15_gram2593_right.bind (run row17503Orientation.signs 14 0xa98090819084904153a8a285918484a082a0431095a8a28540a1a081) = box17503_15_gram2597_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98090819084904153a8a285918484a082a0431095a8a28540a1a081 box17503_15_gram2597_run0_eq (box17503_15_gram2597_run8_eq)

private def box17503_15_gram2597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2597_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2597_left : Option (Grid 11) := box17503_15_gram2597_leftRows.map Grid.ofRows
private theorem box17503_15_gram2597_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2597_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2597_left := by decide +kernel

private def box17503_15_gram2597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2597_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2597_right : Option (Grid 11) := box17503_15_gram2597_rightRows.map Grid.ofRows
private theorem box17503_15_gram2597_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2597_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2597_right := by decide +kernel

private def box17503_15_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2597_left.bind (run row17503Orientation.signs 8 0x40939052438184a09580431093a892a890a850a8928595a3a94340a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2598_run0 : Option (Grid 11) := box17503_15_gram2598_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2598_run0_eq : (box17503_15_gram2597_left.bind (run row17503Orientation.signs 8 0x40939052438184a09580431093a892a890a850a8928595a3a94340a1a38193814381a0818031)) = box17503_15_gram2598_run0 := by decide +kernel

private def box17503_15_gram2598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2598_run0.bind (run row17503Orientation.signs 8 0x40939052438184a09580431093a892a890a850a89285))).map Grid.toRows)
private def box17503_15_gram2598_run8 : Option (Grid 11) := box17503_15_gram2598_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2598_run8_eq : (box17503_15_gram2598_run0.bind (run row17503Orientation.signs 8 0x40939052438184a09580431093a892a890a850a89285)) = box17503_15_gram2598_run8 := by decide +kernel

private def box17503_15_gram2598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2598_run8.bind (run row17503Orientation.signs 3 0x409390524381))).map Grid.toRows)
private def box17503_15_gram2598_run16 : Option (Grid 11) := box17503_15_gram2598_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2598_run16_eq : (box17503_15_gram2598_run8.bind (run row17503Orientation.signs 3 0x409390524381)) = box17503_15_gram2598_run16 := by decide +kernel

private theorem box17503_15_gram2598_run : box17503_15_gram2597_left.bind (run row17503Orientation.signs 19 0x40939052438184a09580431093a892a890a850a8928595a3a94340a1a38193814381a0818031) = box17503_15_gram2598_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x40939052438184a09580431093a892a890a850a8928595a3a94340a1a38193814381a0818031 box17503_15_gram2598_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40939052438184a09580431093a892a890a850a89285 box17503_15_gram2598_run8_eq (box17503_15_gram2598_run16_eq))

def box17503_15_gram2598 : Tree 11 := .close 19 0x40939052438184a09580431093a892a890a850a8928595a3a94340a1a38193814381a0818031
private theorem box17503_15_gram2598_checked : box17503_15_gram2598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2597_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2598_run (by decide +kernel)

private def box17503_15_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2597_right.bind (run row17503Orientation.signs 8 0x8094905284a140a1a08192a850a8928595a3a183a943a381938143818031))).map Grid.toRows)
private def box17503_15_gram2599_run0 : Option (Grid 11) := box17503_15_gram2599_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2599_run0_eq : (box17503_15_gram2597_right.bind (run row17503Orientation.signs 8 0x8094905284a140a1a08192a850a8928595a3a183a943a381938143818031)) = box17503_15_gram2599_run0 := by decide +kernel

private def box17503_15_gram2599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2599_run0.bind (run row17503Orientation.signs 7 0x8094905284a140a1a08192a850a8))).map Grid.toRows)
private def box17503_15_gram2599_run8 : Option (Grid 11) := box17503_15_gram2599_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2599_run8_eq : (box17503_15_gram2599_run0.bind (run row17503Orientation.signs 7 0x8094905284a140a1a08192a850a8)) = box17503_15_gram2599_run8 := by decide +kernel

private theorem box17503_15_gram2599_run : box17503_15_gram2597_right.bind (run row17503Orientation.signs 15 0x8094905284a140a1a08192a850a8928595a3a183a943a381938143818031) = box17503_15_gram2599_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905284a140a1a08192a850a8928595a3a183a943a381938143818031 box17503_15_gram2599_run0_eq (box17503_15_gram2599_run8_eq)

def box17503_15_gram2599 : Tree 11 := .close 15 0x8094905284a140a1a08192a850a8928595a3a183a943a381938143818031
private theorem box17503_15_gram2599_checked : box17503_15_gram2599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2597_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2599_run (by decide +kernel)

def box17503_15_gram2597 : Tree 11 := .split 14 0xa98090819084904153a8a285918484a082a0431095a8a28540a1a081 1 8 (117554285930045) box17503_15_gram2598 box17503_15_gram2599
private theorem box17503_15_gram2597_checked : box17503_15_gram2597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2593_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2597_run box17503_15_gram2597_left_eq box17503_15_gram2597_right_eq box17503_15_gram2598_checked box17503_15_gram2599_checked

def box17503_15_gram2593 : Tree 11 := .split 14 0x51a482a0a285438184a082a050a487a343a140a1a271a341a041a031 8 10 (-41473249224938) box17503_15_gram2594 box17503_15_gram2597
private theorem box17503_15_gram2593_checked : box17503_15_gram2593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2585_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2593_run box17503_15_gram2593_left_eq box17503_15_gram2593_right_eq box17503_15_gram2594_checked box17503_15_gram2597_checked

def box17503_15_gram2585 : Tree 11 := .split 1 0x8031 1 10 (188816934543098) box17503_15_gram2586 box17503_15_gram2593
private theorem box17503_15_gram2585_checked : box17503_15_gram2585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2584_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2585_run box17503_15_gram2585_left_eq box17503_15_gram2585_right_eq box17503_15_gram2586_checked box17503_15_gram2593_checked

private theorem box17503_15_gram2600_run : box17503_15_gram2584_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2584_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2584_right

private def box17503_15_gram2600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2584_right 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2600_left : Option (Grid 11) := box17503_15_gram2600_leftRows.map Grid.ofRows
private theorem box17503_15_gram2600_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2584_right 0 0 8 10 (-41473249224938) false = box17503_15_gram2600_left := by decide +kernel

private def box17503_15_gram2600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2584_right 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2600_right : Option (Grid 11) := box17503_15_gram2600_rightRows.map Grid.ofRows
private theorem box17503_15_gram2600_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2584_right 0 0 8 10 (-41473249224938) true = box17503_15_gram2600_right := by decide +kernel

private def box17503_15_gram2601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2600_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a487a3a37151a8a183))).map Grid.toRows)
private def box17503_15_gram2601_run0 : Option (Grid 11) := box17503_15_gram2601_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2601_run0_eq : (box17503_15_gram2600_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a487a3a37151a8a183)) = box17503_15_gram2601_run0 := by decide +kernel

private def box17503_15_gram2601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2601_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram2601_run8 : Option (Grid 11) := box17503_15_gram2601_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2601_run8_eq : (box17503_15_gram2601_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram2601_run8 := by decide +kernel

private theorem box17503_15_gram2601_run : box17503_15_gram2600_left.bind (run row17503Orientation.signs 9 0x51a454a151a454a151a487a3a37151a8a183) = box17503_15_gram2601_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a151a487a3a37151a8a183 box17503_15_gram2601_run0_eq (box17503_15_gram2601_run8_eq)

private def box17503_15_gram2601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2601_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2601_left : Option (Grid 11) := box17503_15_gram2601_leftRows.map Grid.ofRows
private theorem box17503_15_gram2601_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2601_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2601_left := by decide +kernel

private def box17503_15_gram2601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2601_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2601_right : Option (Grid 11) := box17503_15_gram2601_rightRows.map Grid.ofRows
private theorem box17503_15_gram2601_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2601_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2601_right := by decide +kernel

private def box17503_15_gram2602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2601_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981a18343818031))).map Grid.toRows)
private def box17503_15_gram2602_run0 : Option (Grid 11) := box17503_15_gram2602_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2602_run0_eq : (box17503_15_gram2601_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981a18343818031)) = box17503_15_gram2602_run0 := by decide +kernel

private def box17503_15_gram2602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2602_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram2602_run8 : Option (Grid 11) := box17503_15_gram2602_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2602_run8_eq : (box17503_15_gram2602_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram2602_run8 := by decide +kernel

private theorem box17503_15_gram2602_run : box17503_15_gram2601_left.bind (run row17503Orientation.signs 9 0x91a4a98191a4a98191a4a981a18343818031) = box17503_15_gram2602_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a98191a4a98191a4a981a18343818031 box17503_15_gram2602_run0_eq (box17503_15_gram2602_run8_eq)

private def box17503_15_gram2602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2602_run8 0 0 1 10 (187255615415507) false).map Grid.toRows)
private def box17503_15_gram2602_left : Option (Grid 11) := box17503_15_gram2602_leftRows.map Grid.ofRows
private theorem box17503_15_gram2602_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2602_run8 0 0 1 10 (187255615415507) false = box17503_15_gram2602_left := by decide +kernel

private def box17503_15_gram2602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2602_run8 0 0 1 10 (187255615415507) true).map Grid.toRows)
private def box17503_15_gram2602_right : Option (Grid 11) := box17503_15_gram2602_rightRows.map Grid.ofRows
private theorem box17503_15_gram2602_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2602_run8 0 0 1 10 (187255615415507) true = box17503_15_gram2602_right := by decide +kernel

private def box17503_15_gram2603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2602_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a25153a851a850a884a1a981a3819381a081))).map Grid.toRows)
private def box17503_15_gram2603_run0 : Option (Grid 11) := box17503_15_gram2603_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2603_run0_eq : (box17503_15_gram2602_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a25153a851a850a884a1a981a3819381a081)) = box17503_15_gram2603_run0 := by decide +kernel

private def box17503_15_gram2603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2603_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a251))).map Grid.toRows)
private def box17503_15_gram2603_run8 : Option (Grid 11) := box17503_15_gram2603_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2603_run8_eq : (box17503_15_gram2603_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a251)) = box17503_15_gram2603_run8 := by decide +kernel

private def box17503_15_gram2603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2603_run8.bind (run row17503Orientation.signs 6 0x80949052928582a095a8a285))).map Grid.toRows)
private def box17503_15_gram2603_run16 : Option (Grid 11) := box17503_15_gram2603_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2603_run16_eq : (box17503_15_gram2603_run8.bind (run row17503Orientation.signs 6 0x80949052928582a095a8a285)) = box17503_15_gram2603_run16 := by decide +kernel

private theorem box17503_15_gram2603_run : box17503_15_gram2602_left.bind (run row17503Orientation.signs 22 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a25153a851a850a884a1a981a3819381a081) = box17503_15_gram2603_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a25153a851a850a884a1a981a3819381a081 box17503_15_gram2603_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a251 box17503_15_gram2603_run8_eq (box17503_15_gram2603_run16_eq))

def box17503_15_gram2603 : Tree 11 := .close 22 0x80949052928582a095a8a28595a3a94382a093a8a94343814081a25153a851a850a884a1a981a3819381a081
private theorem box17503_15_gram2603_checked : box17503_15_gram2603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2602_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2603_run (by decide +kernel)

private def box17503_15_gram2604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2602_right.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a94387a184a1a981a3819381a081a271a031))).map Grid.toRows)
private def box17503_15_gram2604_run0 : Option (Grid 11) := box17503_15_gram2604_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2604_run0_eq : (box17503_15_gram2602_right.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a94387a184a1a981a3819381a081a271a031)) = box17503_15_gram2604_run0 := by decide +kernel

private def box17503_15_gram2604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2604_run0.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a943))).map Grid.toRows)
private def box17503_15_gram2604_run8 : Option (Grid 11) := box17503_15_gram2604_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2604_run8_eq : (box17503_15_gram2604_run0.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a943)) = box17503_15_gram2604_run8 := by decide +kernel

private def box17503_15_gram2604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2604_run8.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a8))).map Grid.toRows)
private def box17503_15_gram2604_run16 : Option (Grid 11) := box17503_15_gram2604_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2604_run16_eq : (box17503_15_gram2604_run8.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a8)) = box17503_15_gram2604_run16 := by decide +kernel

private def box17503_15_gram2604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2604_run16.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a943))).map Grid.toRows)
private def box17503_15_gram2604_run24 : Option (Grid 11) := box17503_15_gram2604_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2604_run24_eq : (box17503_15_gram2604_run16.bind (run row17503Orientation.signs 8 0x312032a993a82197a285928591a495a37183a943)) = box17503_15_gram2604_run24 := by decide +kernel

private def box17503_15_gram2604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2604_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_15_gram2604_run32 : Option (Grid 11) := box17503_15_gram2604_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2604_run32_eq : (box17503_15_gram2604_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_15_gram2604_run32 := by decide +kernel

private theorem box17503_15_gram2604_run : box17503_15_gram2602_right.bind (run row17503Orientation.signs 34 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a94387a184a1a981a3819381a081a271a031) = box17503_15_gram2604_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a94387a184a1a981a3819381a081a271a031 box17503_15_gram2604_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a943 box17503_15_gram2604_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a8 box17503_15_gram2604_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a993a82197a285928591a495a37183a943 box17503_15_gram2604_run24_eq (box17503_15_gram2604_run32_eq))))

def box17503_15_gram2604 : Tree 11 := .close 34 0x312032a993a82197a285928591a495a37183a94397814381a371725182a0215075a893a853a891a851a850a891a487a37183a94387a184a1a981a3819381a081a271a031
private theorem box17503_15_gram2604_checked : box17503_15_gram2604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2602_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2604_run (by decide +kernel)

def box17503_15_gram2602 : Tree 11 := .split 9 0x91a4a98191a4a98191a4a981a18343818031 1 10 (187255615415507) box17503_15_gram2603 box17503_15_gram2604
private theorem box17503_15_gram2602_checked : box17503_15_gram2602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2601_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2602_run box17503_15_gram2602_left_eq box17503_15_gram2602_right_eq box17503_15_gram2603_checked box17503_15_gram2604_checked

private def box17503_15_gram2605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2601_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a08387a184a140a1a981a381a08150818031))).map Grid.toRows)
private def box17503_15_gram2605_run0 : Option (Grid 11) := box17503_15_gram2605_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run0_eq : (box17503_15_gram2601_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a08387a184a140a1a981a381a08150818031)) = box17503_15_gram2605_run0 := by decide +kernel

private def box17503_15_gram2605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a083))).map Grid.toRows)
private def box17503_15_gram2605_run8 : Option (Grid 11) := box17503_15_gram2605_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run8_eq : (box17503_15_gram2605_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a083)) = box17503_15_gram2605_run8 := by decide +kernel

private def box17503_15_gram2605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a941))).map Grid.toRows)
private def box17503_15_gram2605_run16 : Option (Grid 11) := box17503_15_gram2605_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run16_eq : (box17503_15_gram2605_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a941)) = box17503_15_gram2605_run16 := by decide +kernel

private def box17503_15_gram2605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run16.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8))).map Grid.toRows)
private def box17503_15_gram2605_run24 : Option (Grid 11) := box17503_15_gram2605_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run24_eq : (box17503_15_gram2605_run16.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8)) = box17503_15_gram2605_run24 := by decide +kernel

private def box17503_15_gram2605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run24.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a8))).map Grid.toRows)
private def box17503_15_gram2605_run32 : Option (Grid 11) := box17503_15_gram2605_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run32_eq : (box17503_15_gram2605_run24.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a8)) = box17503_15_gram2605_run32 := by decide +kernel

private def box17503_15_gram2605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run32.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a9439052438140818490))).map Grid.toRows)
private def box17503_15_gram2605_run40 : Option (Grid 11) := box17503_15_gram2605_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run40_eq : (box17503_15_gram2605_run32.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a9439052438140818490)) = box17503_15_gram2605_run40 := by decide +kernel

private def box17503_15_gram2605_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run40.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298))).map Grid.toRows)
private def box17503_15_gram2605_run48 : Option (Grid 11) := box17503_15_gram2605_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run48_eq : (box17503_15_gram2605_run40.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298)) = box17503_15_gram2605_run48 := by decide +kernel

private def box17503_15_gram2605_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run48.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a084909180))).map Grid.toRows)
private def box17503_15_gram2605_run56 : Option (Grid 11) := box17503_15_gram2605_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run56_eq : (box17503_15_gram2605_run48.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943438182a084909180)) = box17503_15_gram2605_run56 := by decide +kernel

private def box17503_15_gram2605_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2605_run56.bind (run row17503Orientation.signs 5 0x321032a993a821988295))).map Grid.toRows)
private def box17503_15_gram2605_run64 : Option (Grid 11) := box17503_15_gram2605_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2605_run64_eq : (box17503_15_gram2605_run56.bind (run row17503Orientation.signs 5 0x321032a993a821988295)) = box17503_15_gram2605_run64 := by decide +kernel

private theorem box17503_15_gram2605_run : box17503_15_gram2601_right.bind (run row17503Orientation.signs 69 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a08387a184a140a1a981a381a08150818031) = box17503_15_gram2605_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a08387a184a140a1a981a381a08150818031 box17503_15_gram2605_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a083 box17503_15_gram2605_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a941 box17503_15_gram2605_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8 box17503_15_gram2605_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a8 box17503_15_gram2605_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a9439052438140818490 box17503_15_gram2605_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298 box17503_15_gram2605_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a993a821988295a285928591a4a943438182a084909180 box17503_15_gram2605_run56_eq (box17503_15_gram2605_run64_eq))))))))

def box17503_15_gram2605 : Tree 11 := .close 69 0x321032a993a821988295a285928591a4a943438182a0849091802130952032a995a893a890a850a8a298a0988295a285a94390524381408184909285905282a093a8a285928582a095a890a8a28595a3a943438182a093a853a8a94384a140a193814381a371a271a94184a091a850a891a490a4a1837183a08387a184a140a1a981a381a08150818031
private theorem box17503_15_gram2605_checked : box17503_15_gram2605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2601_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2605_run (by decide +kernel)

def box17503_15_gram2601 : Tree 11 := .split 9 0x51a454a151a454a151a487a3a37151a8a183 1 8 (141423225660397) box17503_15_gram2602 box17503_15_gram2605
private theorem box17503_15_gram2601_checked : box17503_15_gram2601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2600_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2601_run box17503_15_gram2601_left_eq box17503_15_gram2601_right_eq box17503_15_gram2602_checked box17503_15_gram2605_checked

private def box17503_15_gram2606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2600_right.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8))).map Grid.toRows)
private def box17503_15_gram2606_run0 : Option (Grid 11) := box17503_15_gram2606_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2606_run0_eq : (box17503_15_gram2600_right.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8)) = box17503_15_gram2606_run0 := by decide +kernel

private theorem box17503_15_gram2606_run : box17503_15_gram2600_right.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8) = box17503_15_gram2606_run0 :=
  box17503_15_gram2606_run0_eq

private def box17503_15_gram2606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2606_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2606_left : Option (Grid 11) := box17503_15_gram2606_leftRows.map Grid.ofRows
private theorem box17503_15_gram2606_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2606_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2606_left := by decide +kernel

private def box17503_15_gram2606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2606_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2606_right : Option (Grid 11) := box17503_15_gram2606_rightRows.map Grid.ofRows
private theorem box17503_15_gram2606_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2606_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2606_right := by decide +kernel

private def box17503_15_gram2607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2606_left.bind (run row17503Orientation.signs 5 0x87a3a183a38140818031))).map Grid.toRows)
private def box17503_15_gram2607_run0 : Option (Grid 11) := box17503_15_gram2607_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2607_run0_eq : (box17503_15_gram2606_left.bind (run row17503Orientation.signs 5 0x87a3a183a38140818031)) = box17503_15_gram2607_run0 := by decide +kernel

private theorem box17503_15_gram2607_run : box17503_15_gram2606_left.bind (run row17503Orientation.signs 5 0x87a3a183a38140818031) = box17503_15_gram2607_run0 :=
  box17503_15_gram2607_run0_eq

private def box17503_15_gram2607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2607_run0 0 0 1 10 (187171117942485) false).map Grid.toRows)
private def box17503_15_gram2607_left : Option (Grid 11) := box17503_15_gram2607_leftRows.map Grid.ofRows
private theorem box17503_15_gram2607_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2607_run0 0 0 1 10 (187171117942485) false = box17503_15_gram2607_left := by decide +kernel

private def box17503_15_gram2607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2607_run0 0 0 1 10 (187171117942485) true).map Grid.toRows)
private def box17503_15_gram2607_right : Option (Grid 11) := box17503_15_gram2607_rightRows.map Grid.ofRows
private theorem box17503_15_gram2607_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2607_run0 0 0 1 10 (187171117942485) true = box17503_15_gram2607_right := by decide +kernel

private def box17503_15_gram2608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2607_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a851a850a8918484a140a1a381a0819041))).map Grid.toRows)
private def box17503_15_gram2608_run0 : Option (Grid 11) := box17503_15_gram2608_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2608_run0_eq : (box17503_15_gram2607_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a851a850a8918484a140a1a381a0819041)) = box17503_15_gram2608_run0 := by decide +kernel

private def box17503_15_gram2608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2608_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a8))).map Grid.toRows)
private def box17503_15_gram2608_run8 : Option (Grid 11) := box17503_15_gram2608_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2608_run8_eq : (box17503_15_gram2608_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a8)) = box17503_15_gram2608_run8 := by decide +kernel

private def box17503_15_gram2608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2608_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943))).map Grid.toRows)
private def box17503_15_gram2608_run16 : Option (Grid 11) := box17503_15_gram2608_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2608_run16_eq : (box17503_15_gram2608_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943)) = box17503_15_gram2608_run16 := by decide +kernel

private def box17503_15_gram2608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2608_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram2608_run24 : Option (Grid 11) := box17503_15_gram2608_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2608_run24_eq : (box17503_15_gram2608_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram2608_run24 := by decide +kernel

private theorem box17503_15_gram2608_run : box17503_15_gram2607_left.bind (run row17503Orientation.signs 25 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a851a850a8918484a140a1a381a0819041) = box17503_15_gram2608_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a851a850a8918484a140a1a381a0819041 box17503_15_gram2608_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a8 box17503_15_gram2608_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098905292a8a285928582a0a285a943 box17503_15_gram2608_run16_eq (box17503_15_gram2608_run24_eq)))

def box17503_15_gram2608 : Tree 11 := .close 25 0x84104098905292a8a285928582a0a285a943954354a1a9819381438182a0a25053a851a850a8918484a140a1a381a0819041
private theorem box17503_15_gram2608_checked : box17503_15_gram2608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2607_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2608_run (by decide +kernel)

private def box17503_15_gram2609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2607_right.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a850a49184718387a184a140a1a041a031))).map Grid.toRows)
private def box17503_15_gram2609_run0 : Option (Grid 11) := box17503_15_gram2609_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2609_run0_eq : (box17503_15_gram2607_right.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a850a49184718387a184a140a1a041a031)) = box17503_15_gram2609_run0 := by decide +kernel

private def box17503_15_gram2609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2609_run0.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2609_run8 : Option (Grid 11) := box17503_15_gram2609_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2609_run8_eq : (box17503_15_gram2609_run0.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a8)) = box17503_15_gram2609_run8 := by decide +kernel

private def box17503_15_gram2609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2609_run8.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a98197819381))).map Grid.toRows)
private def box17503_15_gram2609_run16 : Option (Grid 11) := box17503_15_gram2609_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2609_run16_eq : (box17503_15_gram2609_run8.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a451a495a354a37083a943a98197819381)) = box17503_15_gram2609_run16 := by decide +kernel

private def box17503_15_gram2609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2609_run16.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a4))).map Grid.toRows)
private def box17503_15_gram2609_run24 : Option (Grid 11) := box17503_15_gram2609_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2609_run24_eq : (box17503_15_gram2609_run16.bind (run row17503Orientation.signs 8 0x841040989083905292717251217091a4)) = box17503_15_gram2609_run24 := by decide +kernel

private theorem box17503_15_gram2609_run : box17503_15_gram2607_right.bind (run row17503Orientation.signs 32 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a850a49184718387a184a140a1a041a031) = box17503_15_gram2609_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a850a49184718387a184a140a1a041a031 box17503_15_gram2609_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a8 box17503_15_gram2609_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989083905292717251217091a451a495a354a37083a943a98197819381 box17503_15_gram2609_run16_eq (box17503_15_gram2609_run24_eq)))

def box17503_15_gram2609 : Tree 11 := .close 32 0x841040989083905292717251217091a451a495a354a37083a943a981978193814381a371725175a853a851a870a850a850a49184718387a184a140a1a041a031
private theorem box17503_15_gram2609_checked : box17503_15_gram2609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2607_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2609_run (by decide +kernel)

def box17503_15_gram2607 : Tree 11 := .split 5 0x87a3a183a38140818031 1 10 (187171117942485) box17503_15_gram2608 box17503_15_gram2609
private theorem box17503_15_gram2607_checked : box17503_15_gram2607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2606_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2607_run box17503_15_gram2607_left_eq box17503_15_gram2607_right_eq box17503_15_gram2608_checked box17503_15_gram2609_checked

private def box17503_15_gram2610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2606_right.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a98151a891a451a4a183718354a191a851a887a1a3819381438150818031))).map Grid.toRows)
private def box17503_15_gram2610_run0 : Option (Grid 11) := box17503_15_gram2610_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2610_run0_eq : (box17503_15_gram2606_right.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a98151a891a451a4a183718354a191a851a887a1a3819381438150818031)) = box17503_15_gram2610_run0 := by decide +kernel

private def box17503_15_gram2610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2610_run0.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a98151a891a451a4a183718354a1))).map Grid.toRows)
private def box17503_15_gram2610_run8 : Option (Grid 11) := box17503_15_gram2610_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2610_run8_eq : (box17503_15_gram2610_run0.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a98151a891a451a4a183718354a1)) = box17503_15_gram2610_run8 := by decide +kernel

private def box17503_15_gram2610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2610_run8.bind (run row17503Orientation.signs 3 0x91a451a487a3))).map Grid.toRows)
private def box17503_15_gram2610_run16 : Option (Grid 11) := box17503_15_gram2610_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2610_run16_eq : (box17503_15_gram2610_run8.bind (run row17503Orientation.signs 3 0x91a451a487a3)) = box17503_15_gram2610_run16 := by decide +kernel

private theorem box17503_15_gram2610_run : box17503_15_gram2606_right.bind (run row17503Orientation.signs 19 0x91a451a487a354a1a98151a891a451a4a183718354a191a851a887a1a3819381438150818031) = box17503_15_gram2610_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a451a487a354a1a98151a891a451a4a183718354a191a851a887a1a3819381438150818031 box17503_15_gram2610_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a451a487a354a1a98151a891a451a4a183718354a1 box17503_15_gram2610_run8_eq (box17503_15_gram2610_run16_eq))

private def box17503_15_gram2610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2610_run16 0 0 1 10 (185582253506889) false).map Grid.toRows)
private def box17503_15_gram2610_left : Option (Grid 11) := box17503_15_gram2610_leftRows.map Grid.ofRows
private theorem box17503_15_gram2610_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2610_run16 0 0 1 10 (185582253506889) false = box17503_15_gram2610_left := by decide +kernel

private def box17503_15_gram2610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2610_run16 0 0 1 10 (185582253506889) true).map Grid.toRows)
private def box17503_15_gram2610_right : Option (Grid 11) := box17503_15_gram2610_rightRows.map Grid.ofRows
private theorem box17503_15_gram2610_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2610_run16 0 0 1 10 (185582253506889) true = box17503_15_gram2610_right := by decide +kernel

private def box17503_15_gram2611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2610_left.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a9819381438182a050a884a140a1a081a371a2519031))).map Grid.toRows)
private def box17503_15_gram2611_run0 : Option (Grid 11) := box17503_15_gram2611_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2611_run0_eq : (box17503_15_gram2610_left.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a9819381438182a050a884a140a1a081a371a2519031)) = box17503_15_gram2611_run0 := by decide +kernel

private def box17503_15_gram2611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2611_run0.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a98193814381))).map Grid.toRows)
private def box17503_15_gram2611_run8 : Option (Grid 11) := box17503_15_gram2611_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2611_run8_eq : (box17503_15_gram2611_run0.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a98193814381)) = box17503_15_gram2611_run8 := by decide +kernel

private def box17503_15_gram2611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2611_run8.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a371))).map Grid.toRows)
private def box17503_15_gram2611_run16 : Option (Grid 11) := box17503_15_gram2611_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2611_run16_eq : (box17503_15_gram2611_run8.bind (run row17503Orientation.signs 8 0x841040989052928595a382a093a853a8a285a943a371)) = box17503_15_gram2611_run16 := by decide +kernel

private def box17503_15_gram2611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2611_run16.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_15_gram2611_run24 : Option (Grid 11) := box17503_15_gram2611_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2611_run24_eq : (box17503_15_gram2611_run16.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_15_gram2611_run24 := by decide +kernel

private theorem box17503_15_gram2611_run : box17503_15_gram2610_left.bind (run row17503Orientation.signs 27 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a9819381438182a050a884a140a1a081a371a2519031) = box17503_15_gram2611_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a9819381438182a050a884a140a1a081a371a2519031 box17503_15_gram2611_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a98193814381 box17503_15_gram2611_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x841040989052928595a382a093a853a8a285a943a371 box17503_15_gram2611_run16_eq (box17503_15_gram2611_run24_eq)))

def box17503_15_gram2611 : Tree 11 := .close 27 0x841040989052928595a382a093a853a8a285a943a37182a093a8a2857183a943a9819381438182a050a884a140a1a081a371a2519031
private theorem box17503_15_gram2611_checked : box17503_15_gram2611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2610_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2611_run (by decide +kernel)

private def box17503_15_gram2612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2610_right.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a94387a184a1a9819381a081a371a271a031))).map Grid.toRows)
private def box17503_15_gram2612_run0 : Option (Grid 11) := box17503_15_gram2612_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2612_run0_eq : (box17503_15_gram2610_right.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a94387a184a1a9819381a081a371a271a031)) = box17503_15_gram2612_run0 := by decide +kernel

private def box17503_15_gram2612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2612_run0.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a943))).map Grid.toRows)
private def box17503_15_gram2612_run8 : Option (Grid 11) := box17503_15_gram2612_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2612_run8_eq : (box17503_15_gram2612_run0.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a943)) = box17503_15_gram2612_run8 := by decide +kernel

private def box17503_15_gram2612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2612_run8.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a943))).map Grid.toRows)
private def box17503_15_gram2612_run16 : Option (Grid 11) := box17503_15_gram2612_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2612_run16_eq : (box17503_15_gram2612_run8.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a497a3a943)) = box17503_15_gram2612_run16 := by decide +kernel

private theorem box17503_15_gram2612_run : box17503_15_gram2610_right.bind (run row17503Orientation.signs 24 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a94387a184a1a9819381a081a371a271a031) = box17503_15_gram2612_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a94387a184a1a9819381a081a371a271a031 box17503_15_gram2612_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a943 box17503_15_gram2612_run8_eq (box17503_15_gram2612_run16_eq))

def box17503_15_gram2612 : Tree 11 := .close 24 0x312032a993a82197a28591a497a3a9434381a371725182a075a893a87183a94387a184a1a9819381a081a371a271a031
private theorem box17503_15_gram2612_checked : box17503_15_gram2612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2610_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2612_run (by decide +kernel)

def box17503_15_gram2610 : Tree 11 := .split 19 0x91a451a487a354a1a98151a891a451a4a183718354a191a851a887a1a3819381438150818031 1 10 (185582253506889) box17503_15_gram2611 box17503_15_gram2612
private theorem box17503_15_gram2610_checked : box17503_15_gram2610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2606_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2610_run box17503_15_gram2610_left_eq box17503_15_gram2610_right_eq box17503_15_gram2611_checked box17503_15_gram2612_checked

def box17503_15_gram2606 : Tree 11 := .split 7 0x51a454a151a454a151a495a851a8 1 8 (141423225660397) box17503_15_gram2607 box17503_15_gram2610
private theorem box17503_15_gram2606_checked : box17503_15_gram2606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2600_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2606_run box17503_15_gram2606_left_eq box17503_15_gram2606_right_eq box17503_15_gram2607_checked box17503_15_gram2610_checked

def box17503_15_gram2600 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram2601 box17503_15_gram2606
private theorem box17503_15_gram2600_checked : box17503_15_gram2600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2584_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2600_run box17503_15_gram2600_left_eq box17503_15_gram2600_right_eq box17503_15_gram2601_checked box17503_15_gram2606_checked

def box17503_15_gram2584 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2585 box17503_15_gram2600
theorem box17503_15_gram2584_checked : box17503_15_gram2584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2583_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2584_run box17503_15_gram2584_left_eq box17503_15_gram2584_right_eq box17503_15_gram2585_checked box17503_15_gram2600_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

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
private theorem box17503_14_gram2362_run : box17503_14_gram2336_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2336_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2336_right

private def box17503_14_gram2362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2336_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2362_left : Option (Grid 11) := box17503_14_gram2362_leftRows.map Grid.ofRows
private theorem box17503_14_gram2362_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2336_right 0 0 1 8 (128795131357800) false = box17503_14_gram2362_left := by decide +kernel

private def box17503_14_gram2362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2336_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2362_right : Option (Grid 11) := box17503_14_gram2362_rightRows.map Grid.ofRows
private theorem box17503_14_gram2362_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2336_right 0 0 1 8 (128795131357800) true = box17503_14_gram2362_right := by decide +kernel

private def box17503_14_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2362_left.bind (run row17503Orientation.signs 8 0x918484314310403143104381403184a043104381403184a043104381408184a090a4a08140818031))).map Grid.toRows)
private def box17503_14_gram2363_run0 : Option (Grid 11) := box17503_14_gram2363_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2363_run0_eq : (box17503_14_gram2362_left.bind (run row17503Orientation.signs 8 0x918484314310403143104381403184a043104381403184a043104381408184a090a4a08140818031)) = box17503_14_gram2363_run0 := by decide +kernel

private def box17503_14_gram2363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2363_run0.bind (run row17503Orientation.signs 8 0x918484314310403143104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_14_gram2363_run8 : Option (Grid 11) := box17503_14_gram2363_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2363_run8_eq : (box17503_14_gram2363_run0.bind (run row17503Orientation.signs 8 0x918484314310403143104381403184a043104381403184a0)) = box17503_14_gram2363_run8 := by decide +kernel

private def box17503_14_gram2363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2363_run8.bind (run row17503Orientation.signs 4 0x9184843143104031))).map Grid.toRows)
private def box17503_14_gram2363_run16 : Option (Grid 11) := box17503_14_gram2363_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2363_run16_eq : (box17503_14_gram2363_run8.bind (run row17503Orientation.signs 4 0x9184843143104031)) = box17503_14_gram2363_run16 := by decide +kernel

private theorem box17503_14_gram2363_run : box17503_14_gram2362_left.bind (run row17503Orientation.signs 20 0x918484314310403143104381403184a043104381403184a043104381408184a090a4a08140818031) = box17503_14_gram2363_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x918484314310403143104381403184a043104381403184a043104381408184a090a4a08140818031 box17503_14_gram2363_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x918484314310403143104381403184a043104381403184a0 box17503_14_gram2363_run8_eq (box17503_14_gram2363_run16_eq))

private def box17503_14_gram2363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2363_run16 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2363_left : Option (Grid 11) := box17503_14_gram2363_leftRows.map Grid.ofRows
private theorem box17503_14_gram2363_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2363_run16 0 0 1 10 (163680793849423) false = box17503_14_gram2363_left := by decide +kernel

private def box17503_14_gram2363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2363_run16 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2363_right : Option (Grid 11) := box17503_14_gram2363_rightRows.map Grid.ofRows
private theorem box17503_14_gram2363_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2363_run16 0 0 1 10 (163680793849423) true = box17503_14_gram2363_right := by decide +kernel

private def box17503_14_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2363_left.bind (run row17503Orientation.signs 8 0x9062603292319031213032102193321093a89184a943438184a021a04310a9819381a081a3414031))).map Grid.toRows)
private def box17503_14_gram2364_run0 : Option (Grid 11) := box17503_14_gram2364_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2364_run0_eq : (box17503_14_gram2363_left.bind (run row17503Orientation.signs 8 0x9062603292319031213032102193321093a89184a943438184a021a04310a9819381a081a3414031)) = box17503_14_gram2364_run0 := by decide +kernel

private def box17503_14_gram2364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2364_run0.bind (run row17503Orientation.signs 8 0x9062603292319031213032102193321093a89184a9434381))).map Grid.toRows)
private def box17503_14_gram2364_run8 : Option (Grid 11) := box17503_14_gram2364_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2364_run8_eq : (box17503_14_gram2364_run0.bind (run row17503Orientation.signs 8 0x9062603292319031213032102193321093a89184a9434381)) = box17503_14_gram2364_run8 := by decide +kernel

private def box17503_14_gram2364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2364_run8.bind (run row17503Orientation.signs 4 0x9062603292319031))).map Grid.toRows)
private def box17503_14_gram2364_run16 : Option (Grid 11) := box17503_14_gram2364_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2364_run16_eq : (box17503_14_gram2364_run8.bind (run row17503Orientation.signs 4 0x9062603292319031)) = box17503_14_gram2364_run16 := by decide +kernel

private theorem box17503_14_gram2364_run : box17503_14_gram2363_left.bind (run row17503Orientation.signs 20 0x9062603292319031213032102193321093a89184a943438184a021a04310a9819381a081a3414031) = box17503_14_gram2364_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9062603292319031213032102193321093a89184a943438184a021a04310a9819381a081a3414031 box17503_14_gram2364_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9062603292319031213032102193321093a89184a9434381 box17503_14_gram2364_run8_eq (box17503_14_gram2364_run16_eq))

def box17503_14_gram2364 : Tree 11 := .close 20 0x9062603292319031213032102193321093a89184a943438184a021a04310a9819381a081a3414031
private theorem box17503_14_gram2364_checked : box17503_14_gram2364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2363_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2364_run (by decide +kernel)

private def box17503_14_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2363_right.bind (run row17503Orientation.signs 4 0xa9819381a0414031))).map Grid.toRows)
private def box17503_14_gram2365_run0 : Option (Grid 11) := box17503_14_gram2365_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2365_run0_eq : (box17503_14_gram2363_right.bind (run row17503Orientation.signs 4 0xa9819381a0414031)) = box17503_14_gram2365_run0 := by decide +kernel

private theorem box17503_14_gram2365_run : box17503_14_gram2363_right.bind (run row17503Orientation.signs 4 0xa9819381a0414031) = box17503_14_gram2365_run0 :=
  box17503_14_gram2365_run0_eq

private def box17503_14_gram2365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2365_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2365_left : Option (Grid 11) := box17503_14_gram2365_leftRows.map Grid.ofRows
private theorem box17503_14_gram2365_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2365_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2365_left := by decide +kernel

private def box17503_14_gram2365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2365_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2365_right : Option (Grid 11) := box17503_14_gram2365_rightRows.map Grid.ofRows
private theorem box17503_14_gram2365_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2365_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2365_right := by decide +kernel

private def box17503_14_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2365_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a25095a893a890a850a8a943a341))).map Grid.toRows)
private def box17503_14_gram2366_run0 : Option (Grid 11) := box17503_14_gram2366_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2366_run0_eq : (box17503_14_gram2365_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a25095a893a890a850a8a943a341)) = box17503_14_gram2366_run0 := by decide +kernel

private def box17503_14_gram2366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2366_run0.bind (run row17503Orientation.signs 5 0x80949052923132a021a0))).map Grid.toRows)
private def box17503_14_gram2366_run8 : Option (Grid 11) := box17503_14_gram2366_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2366_run8_eq : (box17503_14_gram2366_run0.bind (run row17503Orientation.signs 5 0x80949052923132a021a0)) = box17503_14_gram2366_run8 := by decide +kernel

private theorem box17503_14_gram2366_run : box17503_14_gram2365_left.bind (run row17503Orientation.signs 13 0x80949052923132a021a09580a25095a893a890a850a8a943a341) = box17503_14_gram2366_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x80949052923132a021a09580a25095a893a890a850a8a943a341 box17503_14_gram2366_run0_eq (box17503_14_gram2366_run8_eq)

def box17503_14_gram2366 : Tree 11 := .close 13 0x80949052923132a021a09580a25095a893a890a850a8a943a341
private theorem box17503_14_gram2366_checked : box17503_14_gram2366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2365_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2366_run (by decide +kernel)

private def box17503_14_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2365_right.bind (run row17503Orientation.signs 8 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a021a04310a2854381a081403184a04310))).map Grid.toRows)
private def box17503_14_gram2367_run0 : Option (Grid 11) := box17503_14_gram2367_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2367_run0_eq : (box17503_14_gram2365_right.bind (run row17503Orientation.signs 8 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a021a04310a2854381a081403184a04310)) = box17503_14_gram2367_run0 := by decide +kernel

private def box17503_14_gram2367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2367_run0.bind (run row17503Orientation.signs 8 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a0))).map Grid.toRows)
private def box17503_14_gram2367_run8 : Option (Grid 11) := box17503_14_gram2367_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2367_run8_eq : (box17503_14_gram2367_run0.bind (run row17503Orientation.signs 8 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a0)) = box17503_14_gram2367_run8 := by decide +kernel

private def box17503_14_gram2367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2367_run8.bind (run row17503Orientation.signs 8 0x9062603232919231903121a021303210))).map Grid.toRows)
private def box17503_14_gram2367_run16 : Option (Grid 11) := box17503_14_gram2367_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2367_run16_eq : (box17503_14_gram2367_run8.bind (run row17503Orientation.signs 8 0x9062603232919231903121a021303210)) = box17503_14_gram2367_run16 := by decide +kernel

private theorem box17503_14_gram2367_run : box17503_14_gram2365_right.bind (run row17503Orientation.signs 24 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a021a04310a2854381a081403184a04310) = box17503_14_gram2367_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a021a04310a2854381a081403184a04310 box17503_14_gram2367_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a0 box17503_14_gram2367_run8_eq (box17503_14_gram2367_run16_eq))

def box17503_14_gram2367 : Tree 11 := .close 24 0x9062603232919231903121a02130321093a89184a943a081a341843184a081a021a04310a2854381a081403184a04310
private theorem box17503_14_gram2367_checked : box17503_14_gram2367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2365_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2367_run (by decide +kernel)

def box17503_14_gram2365 : Tree 11 := .split 4 0xa9819381a0414031 8 10 (-15741129565987) box17503_14_gram2366 box17503_14_gram2367
private theorem box17503_14_gram2365_checked : box17503_14_gram2365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2363_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2365_run box17503_14_gram2365_left_eq box17503_14_gram2365_right_eq box17503_14_gram2366_checked box17503_14_gram2367_checked

def box17503_14_gram2363 : Tree 11 := .split 20 0x918484314310403143104381403184a043104381403184a043104381408184a090a4a08140818031 1 10 (163680793849423) box17503_14_gram2364 box17503_14_gram2365
private theorem box17503_14_gram2363_checked : box17503_14_gram2363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2362_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2363_run box17503_14_gram2363_left_eq box17503_14_gram2363_right_eq box17503_14_gram2364_checked box17503_14_gram2365_checked

private def box17503_14_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2362_right.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_14_gram2368_run0 : Option (Grid 11) := box17503_14_gram2368_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2368_run0_eq : (box17503_14_gram2362_right.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_14_gram2368_run0 := by decide +kernel

private theorem box17503_14_gram2368_run : box17503_14_gram2362_right.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_14_gram2368_run0 :=
  box17503_14_gram2368_run0_eq

private def box17503_14_gram2368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2368_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2368_left : Option (Grid 11) := box17503_14_gram2368_leftRows.map Grid.ofRows
private theorem box17503_14_gram2368_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2368_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2368_left := by decide +kernel

private def box17503_14_gram2368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2368_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2368_right : Option (Grid 11) := box17503_14_gram2368_rightRows.map Grid.ofRows
private theorem box17503_14_gram2368_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2368_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2368_right := by decide +kernel

private def box17503_14_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2368_left.bind (run row17503Orientation.signs 2 0x51a484a1))).map Grid.toRows)
private def box17503_14_gram2369_run0 : Option (Grid 11) := box17503_14_gram2369_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2369_run0_eq : (box17503_14_gram2368_left.bind (run row17503Orientation.signs 2 0x51a484a1)) = box17503_14_gram2369_run0 := by decide +kernel

private theorem box17503_14_gram2369_run : box17503_14_gram2368_left.bind (run row17503Orientation.signs 2 0x51a484a1) = box17503_14_gram2369_run0 :=
  box17503_14_gram2369_run0_eq

private def box17503_14_gram2369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2369_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2369_left : Option (Grid 11) := box17503_14_gram2369_leftRows.map Grid.ofRows
private theorem box17503_14_gram2369_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2369_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2369_left := by decide +kernel

private def box17503_14_gram2369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2369_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2369_right : Option (Grid 11) := box17503_14_gram2369_rightRows.map Grid.ofRows
private theorem box17503_14_gram2369_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2369_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2369_right := by decide +kernel

private theorem box17503_14_gram2370_run : box17503_14_gram2369_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2369_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2369_left

private def box17503_14_gram2370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2369_left 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2370_left : Option (Grid 11) := box17503_14_gram2370_leftRows.map Grid.ofRows
private theorem box17503_14_gram2370_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2369_left 0 0 1 8 (140773561118213) false = box17503_14_gram2370_left := by decide +kernel

private def box17503_14_gram2370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2369_left 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2370_right : Option (Grid 11) := box17503_14_gram2370_rightRows.map Grid.ofRows
private theorem box17503_14_gram2370_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2369_left 0 0 1 8 (140773561118213) true = box17503_14_gram2370_right := by decide +kernel

private def box17503_14_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2370_left.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a25095a851a850a89184a381a08140818031))).map Grid.toRows)
private def box17503_14_gram2371_run0 : Option (Grid 11) := box17503_14_gram2371_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2371_run0_eq : (box17503_14_gram2370_left.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a25095a851a850a89184a381a08140818031)) = box17503_14_gram2371_run0 := by decide +kernel

private def box17503_14_gram2371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2371_run0.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a250))).map Grid.toRows)
private def box17503_14_gram2371_run8 : Option (Grid 11) := box17503_14_gram2371_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2371_run8_eq : (box17503_14_gram2371_run0.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a250)) = box17503_14_gram2371_run8 := by decide +kernel

private def box17503_14_gram2371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2371_run8.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130))).map Grid.toRows)
private def box17503_14_gram2371_run16 : Option (Grid 11) := box17503_14_gram2371_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2371_run16_eq : (box17503_14_gram2371_run8.bind (run row17503Orientation.signs 8 0x90626032329193819081923191802130321021939052958193819081923132a02130)) = box17503_14_gram2371_run16 := by decide +kernel

private def box17503_14_gram2371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2371_run16.bind (run row17503Orientation.signs 8 0x906260323291938190819231918021303210))).map Grid.toRows)
private def box17503_14_gram2371_run24 : Option (Grid 11) := box17503_14_gram2371_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2371_run24_eq : (box17503_14_gram2371_run16.bind (run row17503Orientation.signs 8 0x906260323291938190819231918021303210)) = box17503_14_gram2371_run24 := by decide +kernel

private def box17503_14_gram2371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2371_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_14_gram2371_run32 : Option (Grid 11) := box17503_14_gram2371_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2371_run32_eq : (box17503_14_gram2371_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_14_gram2371_run32 := by decide +kernel

private theorem box17503_14_gram2371_run : box17503_14_gram2370_left.bind (run row17503Orientation.signs 33 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a25095a851a850a89184a381a08140818031) = box17503_14_gram2371_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a25095a851a850a89184a381a08140818031 box17503_14_gram2371_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a250 box17503_14_gram2371_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032329193819081923191802130321021939052958193819081923132a02130 box17503_14_gram2371_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906260323291938190819231918021303210 box17503_14_gram2371_run24_eq (box17503_14_gram2371_run32_eq))))

def box17503_14_gram2371 : Tree 11 := .close 33 0x90626032329193819081923191802130321021939052958193819081923132a02130a28591849084938184a082a032a0a25095a851a850a89184a381a08140818031
private theorem box17503_14_gram2371_checked : box17503_14_gram2371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2370_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2371_run (by decide +kernel)

private def box17503_14_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2370_right.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a981918443814081a25184a051a8a381a08140818031))).map Grid.toRows)
private def box17503_14_gram2372_run0 : Option (Grid 11) := box17503_14_gram2372_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2372_run0_eq : (box17503_14_gram2370_right.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a981918443814081a25184a051a8a381a08140818031)) = box17503_14_gram2372_run0 := by decide +kernel

private def box17503_14_gram2372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2372_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a98191844381))).map Grid.toRows)
private def box17503_14_gram2372_run8 : Option (Grid 11) := box17503_14_gram2372_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2372_run8_eq : (box17503_14_gram2372_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a98191844381)) = box17503_14_gram2372_run8 := by decide +kernel

private def box17503_14_gram2372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2372_run8.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2372_run16 : Option (Grid 11) := box17503_14_gram2372_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2372_run16_eq : (box17503_14_gram2372_run8.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2372_run16 := by decide +kernel

private def box17503_14_gram2372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2372_run16.bind (run row17503Orientation.signs 7 0x32a8a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2372_run24 : Option (Grid 11) := box17503_14_gram2372_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2372_run24_eq : (box17503_14_gram2372_run16.bind (run row17503Orientation.signs 7 0x32a8a28582a0a28582a0a28582a0)) = box17503_14_gram2372_run24 := by decide +kernel

private theorem box17503_14_gram2372_run : box17503_14_gram2370_right.bind (run row17503Orientation.signs 31 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a981918443814081a25184a051a8a381a08140818031) = box17503_14_gram2372_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a981918443814081a25184a051a8a381a08140818031 box17503_14_gram2372_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a98191844381 box17503_14_gram2372_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2372_run16_eq (box17503_14_gram2372_run24_eq)))

private def box17503_14_gram2372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2372_run24 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2372_left : Option (Grid 11) := box17503_14_gram2372_leftRows.map Grid.ofRows
private theorem box17503_14_gram2372_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2372_run24 0 0 1 10 (157516641170946) false = box17503_14_gram2372_left := by decide +kernel

private def box17503_14_gram2372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2372_run24 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2372_right : Option (Grid 11) := box17503_14_gram2372_rightRows.map Grid.ofRows
private theorem box17503_14_gram2372_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2372_run24 0 0 1 10 (157516641170946) true = box17503_14_gram2372_right := by decide +kernel

private def box17503_14_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2372_left.bind (run row17503Orientation.signs 8 0x934242a143212130321021a442934381923184a021a0324093a84298a285a94340a1a381a081923182a042a0))).map Grid.toRows)
private def box17503_14_gram2373_run0 : Option (Grid 11) := box17503_14_gram2373_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2373_run0_eq : (box17503_14_gram2372_left.bind (run row17503Orientation.signs 8 0x934242a143212130321021a442934381923184a021a0324093a84298a285a94340a1a381a081923182a042a0)) = box17503_14_gram2373_run0 := by decide +kernel

private def box17503_14_gram2373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2373_run0.bind (run row17503Orientation.signs 8 0x934242a143212130321021a442934381923184a021a0324093a84298))).map Grid.toRows)
private def box17503_14_gram2373_run8 : Option (Grid 11) := box17503_14_gram2373_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2373_run8_eq : (box17503_14_gram2373_run0.bind (run row17503Orientation.signs 8 0x934242a143212130321021a442934381923184a021a0324093a84298)) = box17503_14_gram2373_run8 := by decide +kernel

private def box17503_14_gram2373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2373_run8.bind (run row17503Orientation.signs 6 0x934242a143212130321021a4))).map Grid.toRows)
private def box17503_14_gram2373_run16 : Option (Grid 11) := box17503_14_gram2373_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2373_run16_eq : (box17503_14_gram2373_run8.bind (run row17503Orientation.signs 6 0x934242a143212130321021a4)) = box17503_14_gram2373_run16 := by decide +kernel

private theorem box17503_14_gram2373_run : box17503_14_gram2372_left.bind (run row17503Orientation.signs 22 0x934242a143212130321021a442934381923184a021a0324093a84298a285a94340a1a381a081923182a042a0) = box17503_14_gram2373_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x934242a143212130321021a442934381923184a021a0324093a84298a285a94340a1a381a081923182a042a0 box17503_14_gram2373_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a143212130321021a442934381923184a021a0324093a84298 box17503_14_gram2373_run8_eq (box17503_14_gram2373_run16_eq))

def box17503_14_gram2373 : Tree 11 := .close 22 0x934242a143212130321021a442934381923184a021a0324093a84298a285a94340a1a381a081923182a042a0
private theorem box17503_14_gram2373_checked : box17503_14_gram2373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2372_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2373_run (by decide +kernel)

private def box17503_14_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2372_right.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285a94384a140a1a381a041923182a042a0))).map Grid.toRows)
private def box17503_14_gram2374_run0 : Option (Grid 11) := box17503_14_gram2374_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2374_run0_eq : (box17503_14_gram2372_right.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285a94384a140a1a381a041923182a042a0)) = box17503_14_gram2374_run0 := by decide +kernel

private def box17503_14_gram2374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2374_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285))).map Grid.toRows)
private def box17503_14_gram2374_run8 : Option (Grid 11) := box17503_14_gram2374_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2374_run8_eq : (box17503_14_gram2374_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285)) = box17503_14_gram2374_run8 := by decide +kernel

private def box17503_14_gram2374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2374_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a932))).map Grid.toRows)
private def box17503_14_gram2374_run16 : Option (Grid 11) := box17503_14_gram2374_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2374_run16_eq : (box17503_14_gram2374_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321091a421a44293a932)) = box17503_14_gram2374_run16 := by decide +kernel

private def box17503_14_gram2374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2374_run16.bind (run row17503Orientation.signs 6 0x943242a1a251a24192319321))).map Grid.toRows)
private def box17503_14_gram2374_run24 : Option (Grid 11) := box17503_14_gram2374_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2374_run24_eq : (box17503_14_gram2374_run16.bind (run row17503Orientation.signs 6 0x943242a1a251a24192319321)) = box17503_14_gram2374_run24 := by decide +kernel

private theorem box17503_14_gram2374_run : box17503_14_gram2372_right.bind (run row17503Orientation.signs 30 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285a94384a140a1a381a041923182a042a0) = box17503_14_gram2374_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285a94384a140a1a381a041923182a042a0 box17503_14_gram2374_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285 box17503_14_gram2374_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a251a24192319321432121305120321091a421a44293a932 box17503_14_gram2374_run16_eq (box17503_14_gram2374_run24_eq)))

def box17503_14_gram2374 : Tree 11 := .close 30 0x943242a1a251a24192319321432121305120321091a421a44293a93242a021a0324093a892a850a84298a285a94384a140a1a381a041923182a042a0
private theorem box17503_14_gram2374_checked : box17503_14_gram2374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2372_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2374_run (by decide +kernel)

def box17503_14_gram2372 : Tree 11 := .split 31 0x32a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0a981918443814081a25184a051a8a381a08140818031 1 10 (157516641170946) box17503_14_gram2373 box17503_14_gram2374
private theorem box17503_14_gram2372_checked : box17503_14_gram2372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2370_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2372_run box17503_14_gram2372_left_eq box17503_14_gram2372_right_eq box17503_14_gram2373_checked box17503_14_gram2374_checked

def box17503_14_gram2370 : Tree 11 := .split 0 0x0 1 8 (140773561118213) box17503_14_gram2371 box17503_14_gram2372
private theorem box17503_14_gram2370_checked : box17503_14_gram2370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2369_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2370_run box17503_14_gram2370_left_eq box17503_14_gram2370_right_eq box17503_14_gram2371_checked box17503_14_gram2372_checked

private def box17503_14_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2369_right.bind (run row17503Orientation.signs 8 0x51a4918484a095a854a8a28540a1a081))).map Grid.toRows)
private def box17503_14_gram2375_run0 : Option (Grid 11) := box17503_14_gram2375_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2375_run0_eq : (box17503_14_gram2369_right.bind (run row17503Orientation.signs 8 0x51a4918484a095a854a8a28540a1a081)) = box17503_14_gram2375_run0 := by decide +kernel

private theorem box17503_14_gram2375_run : box17503_14_gram2369_right.bind (run row17503Orientation.signs 8 0x51a4918484a095a854a8a28540a1a081) = box17503_14_gram2375_run0 :=
  box17503_14_gram2375_run0_eq

private def box17503_14_gram2375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2375_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2375_left : Option (Grid 11) := box17503_14_gram2375_leftRows.map Grid.ofRows
private theorem box17503_14_gram2375_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2375_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2375_left := by decide +kernel

private def box17503_14_gram2375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2375_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2375_right : Option (Grid 11) := box17503_14_gram2375_rightRows.map Grid.ofRows
private theorem box17503_14_gram2375_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2375_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2375_right := by decide +kernel

private def box17503_14_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2375_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380431040a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2376_run0 : Option (Grid 11) := box17503_14_gram2376_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2376_run0_eq : (box17503_14_gram2375_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380431040a1a981a38193814381a0818031)) = box17503_14_gram2376_run0 := by decide +kernel

private def box17503_14_gram2376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2376_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380))).map Grid.toRows)
private def box17503_14_gram2376_run8 : Option (Grid 11) := box17503_14_gram2376_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2376_run8_eq : (box17503_14_gram2376_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380)) = box17503_14_gram2376_run8 := by decide +kernel

private def box17503_14_gram2376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2376_run8.bind (run row17503Orientation.signs 8 0x60736392609290629231903121303210))).map Grid.toRows)
private def box17503_14_gram2376_run16 : Option (Grid 11) := box17503_14_gram2376_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2376_run16_eq : (box17503_14_gram2376_run8.bind (run row17503Orientation.signs 8 0x60736392609290629231903121303210)) = box17503_14_gram2376_run16 := by decide +kernel

private theorem box17503_14_gram2376_run : box17503_14_gram2375_left.bind (run row17503Orientation.signs 24 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380431040a1a981a38193814381a0818031) = box17503_14_gram2376_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380431040a1a981a38193814381a0818031 box17503_14_gram2376_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380 box17503_14_gram2376_run8_eq (box17503_14_gram2376_run16_eq))

def box17503_14_gram2376 : Tree 11 := .close 24 0x6073639260929062923190312130321093a870a8918487a3a94384a021a0a380431040a1a981a38193814381a0818031
private theorem box17503_14_gram2376_checked : box17503_14_gram2376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2375_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2376_run (by decide +kernel)

private def box17503_14_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2375_right.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a051a850a8a981a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2377_run0 : Option (Grid 11) := box17503_14_gram2377_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2377_run0_eq : (box17503_14_gram2375_right.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a051a850a8a981a38193814381a0818031)) = box17503_14_gram2377_run0 := by decide +kernel

private def box17503_14_gram2377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2377_run0.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a0))).map Grid.toRows)
private def box17503_14_gram2377_run8 : Option (Grid 11) := box17503_14_gram2377_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2377_run8_eq : (box17503_14_gram2377_run0.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a0)) = box17503_14_gram2377_run8 := by decide +kernel

private def box17503_14_gram2377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2377_run8.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a0))).map Grid.toRows)
private def box17503_14_gram2377_run16 : Option (Grid 11) := box17503_14_gram2377_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2377_run16_eq : (box17503_14_gram2377_run8.bind (run row17503Orientation.signs 8 0x80949062605465929581923154a032a0213051a4a251403154a032a0)) = box17503_14_gram2377_run16 := by decide +kernel

private def box17503_14_gram2377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2377_run16.bind (run row17503Orientation.signs 6 0x809490626054659295819231))).map Grid.toRows)
private def box17503_14_gram2377_run24 : Option (Grid 11) := box17503_14_gram2377_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2377_run24_eq : (box17503_14_gram2377_run16.bind (run row17503Orientation.signs 6 0x809490626054659295819231)) = box17503_14_gram2377_run24 := by decide +kernel

private theorem box17503_14_gram2377_run : box17503_14_gram2375_right.bind (run row17503Orientation.signs 30 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a051a850a8a981a38193814381a0818031) = box17503_14_gram2377_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a051a850a8a981a38193814381a0818031 box17503_14_gram2377_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a0 box17503_14_gram2377_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80949062605465929581923154a032a0213051a4a251403154a032a0 box17503_14_gram2377_run16_eq (box17503_14_gram2377_run24_eq)))

def box17503_14_gram2377 : Tree 11 := .close 30 0x80949062605465929581923154a032a0213051a4a251403154a032a02130321093a89184a943a25184a021a051a850a8a981a38193814381a0818031
private theorem box17503_14_gram2377_checked : box17503_14_gram2377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2375_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2377_run (by decide +kernel)

def box17503_14_gram2375 : Tree 11 := .split 8 0x51a4918484a095a854a8a28540a1a081 1 8 (140773561118213) box17503_14_gram2376 box17503_14_gram2377
private theorem box17503_14_gram2375_checked : box17503_14_gram2375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2369_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2375_run box17503_14_gram2375_left_eq box17503_14_gram2375_right_eq box17503_14_gram2376_checked box17503_14_gram2377_checked

def box17503_14_gram2369 : Tree 11 := .split 2 0x51a484a1 8 10 (-15741129565987) box17503_14_gram2370 box17503_14_gram2375
private theorem box17503_14_gram2369_checked : box17503_14_gram2369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2368_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2369_run box17503_14_gram2369_left_eq box17503_14_gram2369_right_eq box17503_14_gram2370_checked box17503_14_gram2375_checked

private def box17503_14_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2368_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_14_gram2378_run0 : Option (Grid 11) := box17503_14_gram2378_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2378_run0_eq : (box17503_14_gram2368_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_14_gram2378_run0 := by decide +kernel

private theorem box17503_14_gram2378_run : box17503_14_gram2368_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_14_gram2378_run0 :=
  box17503_14_gram2378_run0_eq

private def box17503_14_gram2378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2378_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2378_left : Option (Grid 11) := box17503_14_gram2378_leftRows.map Grid.ofRows
private theorem box17503_14_gram2378_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2378_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2378_left := by decide +kernel

private def box17503_14_gram2378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2378_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2378_right : Option (Grid 11) := box17503_14_gram2378_rightRows.map Grid.ofRows
private theorem box17503_14_gram2378_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2378_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2378_right := by decide +kernel

private def box17503_14_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2378_left.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_14_gram2379_run0 : Option (Grid 11) := box17503_14_gram2379_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2379_run0_eq : (box17503_14_gram2378_left.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_14_gram2379_run0 := by decide +kernel

private theorem box17503_14_gram2379_run : box17503_14_gram2378_left.bind (run row17503Orientation.signs 1 0x95a8) = box17503_14_gram2379_run0 :=
  box17503_14_gram2379_run0_eq

private def box17503_14_gram2379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2379_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2379_left : Option (Grid 11) := box17503_14_gram2379_leftRows.map Grid.ofRows
private theorem box17503_14_gram2379_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2379_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2379_left := by decide +kernel

private def box17503_14_gram2379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2379_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2379_right : Option (Grid 11) := box17503_14_gram2379_rightRows.map Grid.ofRows
private theorem box17503_14_gram2379_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2379_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2379_right := by decide +kernel

private def box17503_14_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2379_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250431050a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2380_run0 : Option (Grid 11) := box17503_14_gram2380_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2380_run0_eq : (box17503_14_gram2379_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250431050a8918484a140a1a381a0818031)) = box17503_14_gram2380_run0 := by decide +kernel

private def box17503_14_gram2380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2380_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250))).map Grid.toRows)
private def box17503_14_gram2380_run8 : Option (Grid 11) := box17503_14_gram2380_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2380_run8_eq : (box17503_14_gram2380_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250)) = box17503_14_gram2380_run8 := by decide +kernel

private def box17503_14_gram2380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2380_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184))).map Grid.toRows)
private def box17503_14_gram2380_run16 : Option (Grid 11) := box17503_14_gram2380_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2380_run16_eq : (box17503_14_gram2380_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184)) = box17503_14_gram2380_run16 := by decide +kernel

private def box17503_14_gram2380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2380_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a28590529231))).map Grid.toRows)
private def box17503_14_gram2380_run24 : Option (Grid 11) := box17503_14_gram2380_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2380_run24_eq : (box17503_14_gram2380_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a28590529231)) = box17503_14_gram2380_run24 := by decide +kernel

private def box17503_14_gram2380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2380_run24.bind (run row17503Orientation.signs 7 0x321032a921a993a892a8a298a285))).map Grid.toRows)
private def box17503_14_gram2380_run32 : Option (Grid 11) := box17503_14_gram2380_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2380_run32_eq : (box17503_14_gram2380_run24.bind (run row17503Orientation.signs 7 0x321032a921a993a892a8a298a285)) = box17503_14_gram2380_run32 := by decide +kernel

private theorem box17503_14_gram2380_run : box17503_14_gram2379_left.bind (run row17503Orientation.signs 39 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250431050a8918484a140a1a381a0818031) = box17503_14_gram2380_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250431050a8918484a140a1a381a0818031 box17503_14_gram2380_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250 box17503_14_gram2380_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184 box17503_14_gram2380_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a28590529231 box17503_14_gram2380_run24_eq (box17503_14_gram2380_run32_eq))))

def box17503_14_gram2380 : Tree 11 := .close 39 0x321032a921a993a892a8a298a28591a4a94182a0a9809180a2859052923182a032a09580213093a890a8a2859184a943a9819381438184a082a032a0a250431050a8918484a140a1a381a0818031
private theorem box17503_14_gram2380_checked : box17503_14_gram2380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2379_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2380_run (by decide +kernel)

private def box17503_14_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2379_right.bind (run row17503Orientation.signs 8 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a98193814381a25151a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2381_run0 : Option (Grid 11) := box17503_14_gram2381_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2381_run0_eq : (box17503_14_gram2379_right.bind (run row17503Orientation.signs 8 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a98193814381a25151a8918484a1a381a0818031)) = box17503_14_gram2381_run0 := by decide +kernel

private def box17503_14_gram2381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2381_run0.bind (run row17503Orientation.signs 8 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a9819381))).map Grid.toRows)
private def box17503_14_gram2381_run8 : Option (Grid 11) := box17503_14_gram2381_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2381_run8_eq : (box17503_14_gram2381_run0.bind (run row17503Orientation.signs 8 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a9819381)) = box17503_14_gram2381_run8 := by decide +kernel

private def box17503_14_gram2381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2381_run8.bind (run row17503Orientation.signs 7 0xa28582a09231213032a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2381_run16 : Option (Grid 11) := box17503_14_gram2381_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2381_run16_eq : (box17503_14_gram2381_run8.bind (run row17503Orientation.signs 7 0xa28582a09231213032a0a28582a0)) = box17503_14_gram2381_run16 := by decide +kernel

private theorem box17503_14_gram2381_run : box17503_14_gram2379_right.bind (run row17503Orientation.signs 23 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a98193814381a25151a8918484a1a381a0818031) = box17503_14_gram2381_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a98193814381a25151a8918484a1a381a0818031 box17503_14_gram2381_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a9819381 box17503_14_gram2381_run8_eq (box17503_14_gram2381_run16_eq))

private def box17503_14_gram2381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2381_run16 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2381_left : Option (Grid 11) := box17503_14_gram2381_leftRows.map Grid.ofRows
private theorem box17503_14_gram2381_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2381_run16 0 0 1 10 (169844946527899) false = box17503_14_gram2381_left := by decide +kernel

private def box17503_14_gram2381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2381_run16 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2381_right : Option (Grid 11) := box17503_14_gram2381_rightRows.map Grid.ofRows
private theorem box17503_14_gram2381_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2381_run16 0 0 1 10 (169844946527899) true = box17503_14_gram2381_right := by decide +kernel

private def box17503_14_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2381_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a850a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2382_run0 : Option (Grid 11) := box17503_14_gram2382_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2382_run0_eq : (box17503_14_gram2381_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a850a8a285a94384a140a1a381a08182a0)) = box17503_14_gram2382_run0 := by decide +kernel

private def box17503_14_gram2382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2382_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a8))).map Grid.toRows)
private def box17503_14_gram2382_run8 : Option (Grid 11) := box17503_14_gram2382_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2382_run8_eq : (box17503_14_gram2382_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a8)) = box17503_14_gram2382_run8 := by decide +kernel

private def box17503_14_gram2382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2382_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092))).map Grid.toRows)
private def box17503_14_gram2382_run16 : Option (Grid 11) := box17503_14_gram2382_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2382_run16_eq : (box17503_14_gram2382_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a095809540324093a892a84298a2855092)) = box17503_14_gram2382_run16 := by decide +kernel

private def box17503_14_gram2382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2382_run16.bind (run row17503Orientation.signs 6 0x4210409821a44293905242a0))).map Grid.toRows)
private def box17503_14_gram2382_run24 : Option (Grid 11) := box17503_14_gram2382_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2382_run24_eq : (box17503_14_gram2382_run16.bind (run row17503Orientation.signs 6 0x4210409821a44293905242a0)) = box17503_14_gram2382_run24 := by decide +kernel

private theorem box17503_14_gram2382_run : box17503_14_gram2381_left.bind (run row17503Orientation.signs 30 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a850a8a285a94384a140a1a381a08182a0) = box17503_14_gram2382_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a850a8a285a94384a140a1a381a08182a0 box17503_14_gram2382_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a8 box17503_14_gram2382_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821a44293905242a095809540324093a892a84298a2855092 box17503_14_gram2382_run16_eq (box17503_14_gram2382_run24_eq)))

def box17503_14_gram2382 : Tree 11 := .close 30 0x4210409821a44293905242a095809540324093a892a84298a2855092905254a182a042a0958092a851a890a850a8a285a94384a140a1a381a08182a0
private theorem box17503_14_gram2382_checked : box17503_14_gram2382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2381_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2382_run (by decide +kernel)

private def box17503_14_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2381_right.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a49184a94384a154a150a1a381a04182a0))).map Grid.toRows)
private def box17503_14_gram2383_run0 : Option (Grid 11) := box17503_14_gram2383_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2383_run0_eq : (box17503_14_gram2381_right.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a49184a94384a154a150a1a381a04182a0)) = box17503_14_gram2383_run0 := by decide +kernel

private def box17503_14_gram2383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2383_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a4))).map Grid.toRows)
private def box17503_14_gram2383_run8 : Option (Grid 11) := box17503_14_gram2383_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2383_run8_eq : (box17503_14_gram2383_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a4)) = box17503_14_gram2383_run8 := by decide +kernel

private def box17503_14_gram2383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2383_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180))).map Grid.toRows)
private def box17503_14_gram2383_run16 : Option (Grid 11) := box17503_14_gram2383_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2383_run16_eq : (box17503_14_gram2383_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180)) = box17503_14_gram2383_run16 := by decide +kernel

private def box17503_14_gram2383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2383_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2383_run24 : Option (Grid 11) := box17503_14_gram2383_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2383_run24_eq : (box17503_14_gram2383_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2383_run24 := by decide +kernel

private theorem box17503_14_gram2383_run : box17503_14_gram2381_right.bind (run row17503Orientation.signs 25 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a49184a94384a154a150a1a381a04182a0) = box17503_14_gram2383_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a49184a94384a154a150a1a381a04182a0 box17503_14_gram2383_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a4 box17503_14_gram2383_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905290a150a1a9419541a041a98095809180 box17503_14_gram2383_run16_eq (box17503_14_gram2383_run24_eq)))

def box17503_14_gram2383 : Tree 11 := .close 25 0x905290a150a1a9419541a041a9809580918040989052958092a890a850a8a28551a49184a94384a154a150a1a381a04182a0
private theorem box17503_14_gram2383_checked : box17503_14_gram2383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2381_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2383_run (by decide +kernel)

def box17503_14_gram2381 : Tree 11 := .split 23 0xa28582a09231213032a0a28582a0a28582a0a28582a093a8a943a98193814381a25151a8918484a1a381a0818031 1 10 (169844946527899) box17503_14_gram2382 box17503_14_gram2383
private theorem box17503_14_gram2381_checked : box17503_14_gram2381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2379_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2381_run box17503_14_gram2381_left_eq box17503_14_gram2381_right_eq box17503_14_gram2382_checked box17503_14_gram2383_checked

def box17503_14_gram2379 : Tree 11 := .split 1 0x95a8 1 8 (140773561118213) box17503_14_gram2380 box17503_14_gram2381
private theorem box17503_14_gram2379_checked : box17503_14_gram2379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2378_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2379_run box17503_14_gram2379_left_eq box17503_14_gram2379_right_eq box17503_14_gram2380_checked box17503_14_gram2381_checked

private def box17503_14_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2378_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a25151a454a153a851a8a285918484a1a081))).map Grid.toRows)
private def box17503_14_gram2384_run0 : Option (Grid 11) := box17503_14_gram2384_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2384_run0_eq : (box17503_14_gram2378_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a25151a454a153a851a8a285918484a1a081)) = box17503_14_gram2384_run0 := by decide +kernel

private def box17503_14_gram2384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a251))).map Grid.toRows)
private def box17503_14_gram2384_run8 : Option (Grid 11) := box17503_14_gram2384_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2384_run8_eq : (box17503_14_gram2384_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a251)) = box17503_14_gram2384_run8 := by decide +kernel

private def box17503_14_gram2384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130))).map Grid.toRows)
private def box17503_14_gram2384_run16 : Option (Grid 11) := box17503_14_gram2384_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2384_run16_eq : (box17503_14_gram2384_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130)) = box17503_14_gram2384_run16 := by decide +kernel

private def box17503_14_gram2384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a251))).map Grid.toRows)
private def box17503_14_gram2384_run24 : Option (Grid 11) := box17503_14_gram2384_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2384_run24_eq : (box17503_14_gram2384_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a251)) = box17503_14_gram2384_run24 := by decide +kernel

private def box17503_14_gram2384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_run24.bind (run row17503Orientation.signs 6 0x3285a25182a021303285a251))).map Grid.toRows)
private def box17503_14_gram2384_run32 : Option (Grid 11) := box17503_14_gram2384_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2384_run32_eq : (box17503_14_gram2384_run24.bind (run row17503Orientation.signs 6 0x3285a25182a021303285a251)) = box17503_14_gram2384_run32 := by decide +kernel

private theorem box17503_14_gram2384_run : box17503_14_gram2378_right.bind (run row17503Orientation.signs 38 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a25151a454a153a851a8a285918484a1a081) = box17503_14_gram2384_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a25151a454a153a851a8a285918484a1a081 box17503_14_gram2384_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a251 box17503_14_gram2384_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130 box17503_14_gram2384_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x3285a25182a021303285a25182a021303285a25182a021303285a251 box17503_14_gram2384_run24_eq (box17503_14_gram2384_run32_eq))))

private def box17503_14_gram2384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2384_run32 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2384_left : Option (Grid 11) := box17503_14_gram2384_leftRows.map Grid.ofRows
private theorem box17503_14_gram2384_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2384_run32 0 0 1 8 (140773561118213) false = box17503_14_gram2384_left := by decide +kernel

private def box17503_14_gram2384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2384_run32 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2384_right : Option (Grid 11) := box17503_14_gram2384_rightRows.map Grid.ofRows
private theorem box17503_14_gram2384_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2384_run32 0 0 1 8 (140773561118213) true = box17503_14_gram2384_right := by decide +kernel

private def box17503_14_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_left.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a042a032a0a380431050a840a1a0818031))).map Grid.toRows)
private def box17503_14_gram2385_run0 : Option (Grid 11) := box17503_14_gram2385_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2385_run0_eq : (box17503_14_gram2384_left.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a042a032a0a380431050a840a1a0818031)) = box17503_14_gram2385_run0 := by decide +kernel

private def box17503_14_gram2385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2385_run0.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a0))).map Grid.toRows)
private def box17503_14_gram2385_run8 : Option (Grid 11) := box17503_14_gram2385_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2385_run8_eq : (box17503_14_gram2385_run0.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a0)) = box17503_14_gram2385_run8 := by decide +kernel

private def box17503_14_gram2385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2385_run8.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a8))).map Grid.toRows)
private def box17503_14_gram2385_run16 : Option (Grid 11) := box17503_14_gram2385_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2385_run16_eq : (box17503_14_gram2385_run8.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154605442938692659295819231213093a8)) = box17503_14_gram2385_run16 := by decide +kernel

private def box17503_14_gram2385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2385_run16.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154))).map Grid.toRows)
private def box17503_14_gram2385_run24 : Option (Grid 11) := box17503_14_gram2385_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2385_run24_eq : (box17503_14_gram2385_run16.bind (run row17503Orientation.signs 8 0x729192719761726121306120321061982154)) = box17503_14_gram2385_run24 := by decide +kernel

private def box17503_14_gram2385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2385_run24.bind (run row17503Orientation.signs 1 0x7291))).map Grid.toRows)
private def box17503_14_gram2385_run32 : Option (Grid 11) := box17503_14_gram2385_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2385_run32_eq : (box17503_14_gram2385_run24.bind (run row17503Orientation.signs 1 0x7291)) = box17503_14_gram2385_run32 := by decide +kernel

private theorem box17503_14_gram2385_run : box17503_14_gram2384_left.bind (run row17503Orientation.signs 33 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a042a032a0a380431050a840a1a0818031) = box17503_14_gram2385_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a042a032a0a380431050a840a1a0818031 box17503_14_gram2385_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a0 box17503_14_gram2385_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x729192719761726121306120321061982154605442938692659295819231213093a8 box17503_14_gram2385_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x729192719761726121306120321061982154 box17503_14_gram2385_run24_eq (box17503_14_gram2385_run32_eq))))

def box17503_14_gram2385 : Tree 11 := .close 33 0x729192719761726121306120321061982154605442938692659295819231213093a89184a943a9819381438184a054a082a042a032a0a380431050a840a1a0818031
private theorem box17503_14_gram2385_checked : box17503_14_gram2385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2384_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2385_run (by decide +kernel)

private def box17503_14_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2384_right.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1a981a3819381a081a251803182a02130))).map Grid.toRows)
private def box17503_14_gram2386_run0 : Option (Grid 11) := box17503_14_gram2386_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2386_run0_eq : (box17503_14_gram2384_right.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1a981a3819381a081a251803182a02130)) = box17503_14_gram2386_run0 := by decide +kernel

private def box17503_14_gram2386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2386_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1))).map Grid.toRows)
private def box17503_14_gram2386_run8 : Option (Grid 11) := box17503_14_gram2386_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2386_run8_eq : (box17503_14_gram2386_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1)) = box17503_14_gram2386_run8 := by decide +kernel

private def box17503_14_gram2386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2386_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a2512130))).map Grid.toRows)
private def box17503_14_gram2386_run16 : Option (Grid 11) := box17503_14_gram2386_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2386_run16_eq : (box17503_14_gram2386_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219321303210219332a0a2512130)) = box17503_14_gram2386_run16 := by decide +kernel

private def box17503_14_gram2386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2386_run16.bind (run row17503Orientation.signs 5 0x80949062603292312130))).map Grid.toRows)
private def box17503_14_gram2386_run24 : Option (Grid 11) := box17503_14_gram2386_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2386_run24_eq : (box17503_14_gram2386_run16.bind (run row17503Orientation.signs 5 0x80949062603292312130)) = box17503_14_gram2386_run24 := by decide +kernel

private theorem box17503_14_gram2386_run : box17503_14_gram2384_right.bind (run row17503Orientation.signs 29 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1a981a3819381a081a251803182a02130) = box17503_14_gram2386_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1a981a3819381a081a251803182a02130 box17503_14_gram2386_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1 box17503_14_gram2386_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490626032923121303210219321303210219332a0a2512130 box17503_14_gram2386_run16_eq (box17503_14_gram2386_run24_eq)))

def box17503_14_gram2386 : Tree 11 := .close 29 0x809490626032923121303210219321303210219332a0a251213093a89184a943438184a032a0328540a1a981a3819381a081a251803182a02130
private theorem box17503_14_gram2386_checked : box17503_14_gram2386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2384_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2386_run (by decide +kernel)

def box17503_14_gram2384 : Tree 11 := .split 38 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a051a454a1a25151a454a153a851a8a285918484a1a081 1 8 (140773561118213) box17503_14_gram2385 box17503_14_gram2386
private theorem box17503_14_gram2384_checked : box17503_14_gram2384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2378_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2384_run box17503_14_gram2384_left_eq box17503_14_gram2384_right_eq box17503_14_gram2385_checked box17503_14_gram2386_checked

def box17503_14_gram2378 : Tree 11 := .split 2 0x51a4a041 8 10 (-15741129565987) box17503_14_gram2379 box17503_14_gram2384
private theorem box17503_14_gram2378_checked : box17503_14_gram2378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2368_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2378_run box17503_14_gram2378_left_eq box17503_14_gram2378_right_eq box17503_14_gram2379_checked box17503_14_gram2384_checked

def box17503_14_gram2368 : Tree 11 := .split 3 0x903193818031 1 10 (163680793849423) box17503_14_gram2369 box17503_14_gram2378
private theorem box17503_14_gram2368_checked : box17503_14_gram2368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2362_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2368_run box17503_14_gram2368_left_eq box17503_14_gram2368_right_eq box17503_14_gram2369_checked box17503_14_gram2378_checked

def box17503_14_gram2362 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram2363 box17503_14_gram2368
theorem box17503_14_gram2362_checked : box17503_14_gram2362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2336_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2362_run box17503_14_gram2362_left_eq box17503_14_gram2362_right_eq box17503_14_gram2363_checked box17503_14_gram2368_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

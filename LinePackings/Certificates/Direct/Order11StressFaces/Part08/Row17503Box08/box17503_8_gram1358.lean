module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1358_run : box17503_8_gram1336_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1336_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1336_right

private def box17503_8_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1358_left : Option (Grid 11) := box17503_8_gram1358_leftRows.map Grid.ofRows
private theorem box17503_8_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_right 0 0 1 8 (124662301298082) false = box17503_8_gram1358_left := by decide +kernel

private def box17503_8_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1358_right : Option (Grid 11) := box17503_8_gram1358_rightRows.map Grid.ofRows
private theorem box17503_8_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_right 0 0 1 8 (124662301298082) true = box17503_8_gram1358_right := by decide +kernel

private def box17503_8_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1358_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_8_gram1359_run0 : Option (Grid 11) := box17503_8_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1359_run0_eq : (box17503_8_gram1358_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_8_gram1359_run0 := by decide +kernel

private theorem box17503_8_gram1359_run : box17503_8_gram1358_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_8_gram1359_run0 :=
  box17503_8_gram1359_run0_eq

private def box17503_8_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1359_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1359_left : Option (Grid 11) := box17503_8_gram1359_leftRows.map Grid.ofRows
private theorem box17503_8_gram1359_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1359_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1359_left := by decide +kernel

private def box17503_8_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1359_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1359_right : Option (Grid 11) := box17503_8_gram1359_rightRows.map Grid.ofRows
private theorem box17503_8_gram1359_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1359_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1359_right := by decide +kernel

private def box17503_8_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1359_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a454a1438182a0a310431051a484a140a1a081))).map Grid.toRows)
private def box17503_8_gram1360_run0 : Option (Grid 11) := box17503_8_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1360_run0_eq : (box17503_8_gram1359_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a454a1438182a0a310431051a484a140a1a081)) = box17503_8_gram1360_run0 := by decide +kernel

private def box17503_8_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1360_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a454a1))).map Grid.toRows)
private def box17503_8_gram1360_run8 : Option (Grid 11) := box17503_8_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1360_run8_eq : (box17503_8_gram1360_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a454a1)) = box17503_8_gram1360_run8 := by decide +kernel

private theorem box17503_8_gram1360_run : box17503_8_gram1359_left.bind (run row17503Orientation.signs 14 0x82a0a28582a0a28551a454a1438182a0a310431051a484a140a1a081) = box17503_8_gram1360_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a28582a0a28551a454a1438182a0a310431051a484a140a1a081 box17503_8_gram1360_run0_eq (box17503_8_gram1360_run8_eq)

private def box17503_8_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1360_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1360_left : Option (Grid 11) := box17503_8_gram1360_leftRows.map Grid.ofRows
private theorem box17503_8_gram1360_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1360_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram1360_left := by decide +kernel

private def box17503_8_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1360_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1360_right : Option (Grid 11) := box17503_8_gram1360_rightRows.map Grid.ofRows
private theorem box17503_8_gram1360_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1360_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram1360_right := by decide +kernel

private def box17503_8_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1360_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1a98142a053a851a850a8a285918484a1))).map Grid.toRows)
private def box17503_8_gram1361_run0 : Option (Grid 11) := box17503_8_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1361_run0_eq : (box17503_8_gram1360_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1a98142a053a851a850a8a285918484a1)) = box17503_8_gram1361_run0 := by decide +kernel

private def box17503_8_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1361_run0.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1))).map Grid.toRows)
private def box17503_8_gram1361_run8 : Option (Grid 11) := box17503_8_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1361_run8_eq : (box17503_8_gram1361_run0.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1)) = box17503_8_gram1361_run8 := by decide +kernel

private theorem box17503_8_gram1361_run : box17503_8_gram1360_left.bind (run row17503Orientation.signs 16 0x928591a49543a981938191a4605254a1a98142a053a851a850a8a285918484a1) = box17503_8_gram1361_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x928591a49543a981938191a4605254a1a98142a053a851a850a8a285918484a1 box17503_8_gram1361_run0_eq (box17503_8_gram1361_run8_eq)

private def box17503_8_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1361_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1361_left : Option (Grid 11) := box17503_8_gram1361_leftRows.map Grid.ofRows
private theorem box17503_8_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1361_run8 0 0 1 8 (112424931593711) false = box17503_8_gram1361_left := by decide +kernel

private def box17503_8_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1361_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1361_right : Option (Grid 11) := box17503_8_gram1361_rightRows.map Grid.ofRows
private theorem box17503_8_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1361_run8 0 0 1 8 (112424931593711) true = box17503_8_gram1361_right := by decide +kernel

private def box17503_8_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1361_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0a92050a892859184908490839543906284a140a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1362_run0 : Option (Grid 11) := box17503_8_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1362_run0_eq : (box17503_8_gram1361_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0a92050a892859184908490839543906284a140a193814381a0818031)) = box17503_8_gram1362_run0 := by decide +kernel

private def box17503_8_gram1362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1362_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0a92050a89285918490849083))).map Grid.toRows)
private def box17503_8_gram1362_run8 : Option (Grid 11) := box17503_8_gram1362_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1362_run8_eq : (box17503_8_gram1362_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0a92050a89285918490849083)) = box17503_8_gram1362_run8 := by decide +kernel

private def box17503_8_gram1362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1362_run8.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081))).map Grid.toRows)
private def box17503_8_gram1362_run16 : Option (Grid 11) := box17503_8_gram1362_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1362_run16_eq : (box17503_8_gram1362_run8.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081)) = box17503_8_gram1362_run16 := by decide +kernel

private theorem box17503_8_gram1362_run : box17503_8_gram1361_left.bind (run row17503Orientation.signs 21 0x8094905292a1a981408184a021a0a92050a892859184908490839543906284a140a193814381a0818031) = box17503_8_gram1362_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a981408184a021a0a92050a892859184908490839543906284a140a193814381a0818031 box17503_8_gram1362_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a981408184a021a0a92050a89285918490849083 box17503_8_gram1362_run8_eq (box17503_8_gram1362_run16_eq))

def box17503_8_gram1362 : Tree 11 := .close 21 0x8094905292a1a981408184a021a0a92050a892859184908490839543906284a140a193814381a0818031
private theorem box17503_8_gram1362_checked : box17503_8_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1361_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1362_run (by decide +kernel)

private def box17503_8_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1361_right.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a98193814381408182a0328053a851a8918484a1a3818031))).map Grid.toRows)
private def box17503_8_gram1363_run0 : Option (Grid 11) := box17503_8_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1363_run0_eq : (box17503_8_gram1361_right.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a98193814381408182a0328053a851a8918484a1a3818031)) = box17503_8_gram1363_run0 := by decide +kernel

private def box17503_8_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1363_run0.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_8_gram1363_run8 : Option (Grid 11) := box17503_8_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1363_run8_eq : (box17503_8_gram1363_run0.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a981938143814081)) = box17503_8_gram1363_run8 := by decide +kernel

private def box17503_8_gram1363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1363_run8.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a285))).map Grid.toRows)
private def box17503_8_gram1363_run16 : Option (Grid 11) := box17503_8_gram1363_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1363_run16_eq : (box17503_8_gram1363_run8.bind (run row17503Orientation.signs 8 0x4392934242a1432132402130432032a993a892a84298a285)) = box17503_8_gram1363_run16 := by decide +kernel

private def box17503_8_gram1363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1363_run16.bind (run row17503Orientation.signs 4 0x4392934242a14321))).map Grid.toRows)
private def box17503_8_gram1363_run24 : Option (Grid 11) := box17503_8_gram1363_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1363_run24_eq : (box17503_8_gram1363_run16.bind (run row17503Orientation.signs 4 0x4392934242a14321)) = box17503_8_gram1363_run24 := by decide +kernel

private theorem box17503_8_gram1363_run : box17503_8_gram1361_right.bind (run row17503Orientation.signs 28 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a98193814381408182a0328053a851a8918484a1a3818031) = box17503_8_gram1363_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a98193814381408182a0328053a851a8918484a1a3818031 box17503_8_gram1363_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a981938143814081 box17503_8_gram1363_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4392934242a1432132402130432032a993a892a84298a285 box17503_8_gram1363_run16_eq (box17503_8_gram1363_run24_eq)))

def box17503_8_gram1363 : Tree 11 := .close 28 0x4392934242a1432132402130432032a993a892a84298a2859285a943954354a1a98193814381408182a0328053a851a8918484a1a3818031
private theorem box17503_8_gram1363_checked : box17503_8_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1361_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1363_run (by decide +kernel)

def box17503_8_gram1361 : Tree 11 := .split 16 0x928591a49543a981938191a4605254a1a98142a053a851a850a8a285918484a1 1 8 (112424931593711) box17503_8_gram1362 box17503_8_gram1363
private theorem box17503_8_gram1361_checked : box17503_8_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1360_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1361_run box17503_8_gram1361_left_eq box17503_8_gram1361_right_eq box17503_8_gram1362_checked box17503_8_gram1363_checked

private def box17503_8_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1360_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904184a082a0431053a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_8_gram1364_run0 : Option (Grid 11) := box17503_8_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1364_run0_eq : (box17503_8_gram1360_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904184a082a0431053a851a850a8918484a140a1a081)) = box17503_8_gram1364_run0 := by decide +kernel

private def box17503_8_gram1364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1364_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904184a082a0))).map Grid.toRows)
private def box17503_8_gram1364_run8 : Option (Grid 11) := box17503_8_gram1364_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1364_run8_eq : (box17503_8_gram1364_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904184a082a0)) = box17503_8_gram1364_run8 := by decide +kernel

private def box17503_8_gram1364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1364_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_8_gram1364_run16 : Option (Grid 11) := box17503_8_gram1364_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1364_run16_eq : (box17503_8_gram1364_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_8_gram1364_run16 := by decide +kernel

private theorem box17503_8_gram1364_run : box17503_8_gram1360_right.bind (run row17503Orientation.signs 19 0x8410409890529285954354a193814381904184a082a0431053a851a850a8918484a140a1a081) = box17503_8_gram1364_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8410409890529285954354a193814381904184a082a0431053a851a850a8918484a140a1a081 box17503_8_gram1364_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890529285954354a193814381904184a082a0 box17503_8_gram1364_run8_eq (box17503_8_gram1364_run16_eq))

def box17503_8_gram1364 : Tree 11 := .close 19 0x8410409890529285954354a193814381904184a082a0431053a851a850a8918484a140a1a081
private theorem box17503_8_gram1364_checked : box17503_8_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1360_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1364_run (by decide +kernel)

def box17503_8_gram1360 : Tree 11 := .split 14 0x82a0a28582a0a28551a454a1438182a0a310431051a484a140a1a081 8 10 (-59235188271883) box17503_8_gram1361 box17503_8_gram1364
private theorem box17503_8_gram1360_checked : box17503_8_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1359_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1360_run box17503_8_gram1360_left_eq box17503_8_gram1360_right_eq box17503_8_gram1361_checked box17503_8_gram1364_checked

private def box17503_8_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1359_right.bind (run row17503Orientation.signs 6 0x82a0a28582a050a440a1a041))).map Grid.toRows)
private def box17503_8_gram1365_run0 : Option (Grid 11) := box17503_8_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1365_run0_eq : (box17503_8_gram1359_right.bind (run row17503Orientation.signs 6 0x82a0a28582a050a440a1a041)) = box17503_8_gram1365_run0 := by decide +kernel

private theorem box17503_8_gram1365_run : box17503_8_gram1359_right.bind (run row17503Orientation.signs 6 0x82a0a28582a050a440a1a041) = box17503_8_gram1365_run0 :=
  box17503_8_gram1365_run0_eq

private def box17503_8_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1365_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1365_left : Option (Grid 11) := box17503_8_gram1365_leftRows.map Grid.ofRows
private theorem box17503_8_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1365_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1365_left := by decide +kernel

private def box17503_8_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1365_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1365_right : Option (Grid 11) := box17503_8_gram1365_rightRows.map Grid.ofRows
private theorem box17503_8_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1365_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1365_right := by decide +kernel

private def box17503_8_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1365_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981605250a8a28591a4))).map Grid.toRows)
private def box17503_8_gram1366_run0 : Option (Grid 11) := box17503_8_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1366_run0_eq : (box17503_8_gram1365_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981605250a8a28591a4)) = box17503_8_gram1366_run0 := by decide +kernel

private theorem box17503_8_gram1366_run : box17503_8_gram1365_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981605250a8a28591a4) = box17503_8_gram1366_run0 :=
  box17503_8_gram1366_run0_eq

private def box17503_8_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1366_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1366_left : Option (Grid 11) := box17503_8_gram1366_leftRows.map Grid.ofRows
private theorem box17503_8_gram1366_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1366_run0 0 0 1 8 (112424931593711) false = box17503_8_gram1366_left := by decide +kernel

private def box17503_8_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1366_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1366_right : Option (Grid 11) := box17503_8_gram1366_rightRows.map Grid.ofRows
private theorem box17503_8_gram1366_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1366_run0 0 0 1 8 (112424931593711) true = box17503_8_gram1366_right := by decide +kernel

private def box17503_8_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1366_left.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1367_run0 : Option (Grid 11) := box17503_8_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1367_run0_eq : (box17503_8_gram1366_left.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a891849084908384a140a1a3819381a0818031)) = box17503_8_gram1367_run0 := by decide +kernel

private def box17503_8_gram1367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1367_run0.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a89184))).map Grid.toRows)
private def box17503_8_gram1367_run8 : Option (Grid 11) := box17503_8_gram1367_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1367_run8_eq : (box17503_8_gram1367_run0.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a89184)) = box17503_8_gram1367_run8 := by decide +kernel

private def box17503_8_gram1367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1367_run8.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a9439381))).map Grid.toRows)
private def box17503_8_gram1367_run16 : Option (Grid 11) := box17503_8_gram1367_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1367_run16_eq : (box17503_8_gram1367_run8.bind (run row17503Orientation.signs 8 0x90529042408184314230432032a993a892a84298a285928595a3a9439381)) = box17503_8_gram1367_run16 := by decide +kernel

private def box17503_8_gram1367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1367_run16.bind (run row17503Orientation.signs 7 0x90529042408184314230432032a9))).map Grid.toRows)
private def box17503_8_gram1367_run24 : Option (Grid 11) := box17503_8_gram1367_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1367_run24_eq : (box17503_8_gram1367_run16.bind (run row17503Orientation.signs 7 0x90529042408184314230432032a9)) = box17503_8_gram1367_run24 := by decide +kernel

private theorem box17503_8_gram1367_run : box17503_8_gram1366_left.bind (run row17503Orientation.signs 31 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a891849084908384a140a1a3819381a0818031) = box17503_8_gram1367_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a891849084908384a140a1a3819381a0818031 box17503_8_gram1367_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a89184 box17503_8_gram1367_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90529042408184314230432032a993a892a84298a285928595a3a9439381 box17503_8_gram1367_run16_eq (box17503_8_gram1367_run24_eq)))

def box17503_8_gram1367 : Tree 11 := .close 31 0x90529042408184314230432032a993a892a84298a285928595a3a943938143819081408182a042a0431053a891849084908384a140a1a3819381a0818031
private theorem box17503_8_gram1367_checked : box17503_8_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1366_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1367_run (by decide +kernel)

private def box17503_8_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1366_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a042a0648053a886a787a184a1a3819381))).map Grid.toRows)
private def box17503_8_gram1368_run0 : Option (Grid 11) := box17503_8_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1368_run0_eq : (box17503_8_gram1366_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a042a0648053a886a787a184a1a3819381)) = box17503_8_gram1368_run0 := by decide +kernel

private def box17503_8_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1368_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0))).map Grid.toRows)
private def box17503_8_gram1368_run8 : Option (Grid 11) := box17503_8_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1368_run8_eq : (box17503_8_gram1368_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0)) = box17503_8_gram1368_run8 := by decide +kernel

private def box17503_8_gram1368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1368_run8.bind (run row17503Orientation.signs 3 0x432032a993a8))).map Grid.toRows)
private def box17503_8_gram1368_run16 : Option (Grid 11) := box17503_8_gram1368_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1368_run16_eq : (box17503_8_gram1368_run8.bind (run row17503Orientation.signs 3 0x432032a993a8)) = box17503_8_gram1368_run16 := by decide +kernel

private theorem box17503_8_gram1368_run : box17503_8_gram1366_right.bind (run row17503Orientation.signs 19 0x432032a993a84296a285928595a3a9434381408182a042a0648053a886a787a184a1a3819381) = box17503_8_gram1368_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x432032a993a84296a285928595a3a9434381408182a042a0648053a886a787a184a1a3819381 box17503_8_gram1368_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x432032a993a84296a285928595a3a9434381408182a0 box17503_8_gram1368_run8_eq (box17503_8_gram1368_run16_eq))

def box17503_8_gram1368 : Tree 11 := .close 19 0x432032a993a84296a285928595a3a9434381408182a042a0648053a886a787a184a1a3819381
private theorem box17503_8_gram1368_checked : box17503_8_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1366_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1368_run (by decide +kernel)

def box17503_8_gram1366 : Tree 11 := .split 8 0x91a4a98191a4a981605250a8a28591a4 1 8 (112424931593711) box17503_8_gram1367 box17503_8_gram1368
private theorem box17503_8_gram1366_checked : box17503_8_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1365_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1366_run box17503_8_gram1366_left_eq box17503_8_gram1366_right_eq box17503_8_gram1367_checked box17503_8_gram1368_checked

private def box17503_8_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1365_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram1369_run0 : Option (Grid 11) := box17503_8_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1369_run0_eq : (box17503_8_gram1365_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram1369_run0 := by decide +kernel

private theorem box17503_8_gram1369_run : box17503_8_gram1365_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_8_gram1369_run0 :=
  box17503_8_gram1369_run0_eq

private def box17503_8_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1369_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1369_left : Option (Grid 11) := box17503_8_gram1369_leftRows.map Grid.ofRows
private theorem box17503_8_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1369_run0 0 0 1 8 (112424931593711) false = box17503_8_gram1369_left := by decide +kernel

private def box17503_8_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1369_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1369_right : Option (Grid 11) := box17503_8_gram1369_rightRows.map Grid.ofRows
private theorem box17503_8_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1369_run0 0 0 1 8 (112424931593711) true = box17503_8_gram1369_right := by decide +kernel

private def box17503_8_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1369_left.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1370_run0 : Option (Grid 11) := box17503_8_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1370_run0_eq : (box17503_8_gram1369_left.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031)) = box17503_8_gram1370_run0 := by decide +kernel

private def box17503_8_gram1370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1370_run0.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_8_gram1370_run8 : Option (Grid 11) := box17503_8_gram1370_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1370_run8_eq : (box17503_8_gram1370_run0.bind (run row17503Orientation.signs 8 0xa298a285928595a3a943a9819381438182a0)) = box17503_8_gram1370_run8 := by decide +kernel

private def box17503_8_gram1370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1370_run8.bind (run row17503Orientation.signs 1 0xa298))).map Grid.toRows)
private def box17503_8_gram1370_run16 : Option (Grid 11) := box17503_8_gram1370_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1370_run16_eq : (box17503_8_gram1370_run8.bind (run row17503Orientation.signs 1 0xa298)) = box17503_8_gram1370_run16 := by decide +kernel

private theorem box17503_8_gram1370_run : box17503_8_gram1369_left.bind (run row17503Orientation.signs 17 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031) = box17503_8_gram1370_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031 box17503_8_gram1370_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa298a285928595a3a943a9819381438182a0 box17503_8_gram1370_run8_eq (box17503_8_gram1370_run16_eq))

def box17503_8_gram1370 : Tree 11 := .close 17 0xa298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031
private theorem box17503_8_gram1370_checked : box17503_8_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1369_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1370_run (by decide +kernel)

private def box17503_8_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1369_right.bind (run row17503Orientation.signs 8 0x80949052928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1371_run0 : Option (Grid 11) := box17503_8_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1371_run0_eq : (box17503_8_gram1369_right.bind (run row17503Orientation.signs 8 0x80949052928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031)) = box17503_8_gram1371_run0 := by decide +kernel

private def box17503_8_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1371_run0.bind (run row17503Orientation.signs 8 0x80949052928595a3a943a9819381438140819041))).map Grid.toRows)
private def box17503_8_gram1371_run8 : Option (Grid 11) := box17503_8_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1371_run8_eq : (box17503_8_gram1371_run0.bind (run row17503Orientation.signs 8 0x80949052928595a3a943a9819381438140819041)) = box17503_8_gram1371_run8 := by decide +kernel

private def box17503_8_gram1371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1371_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_8_gram1371_run16 : Option (Grid 11) := box17503_8_gram1371_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1371_run16_eq : (box17503_8_gram1371_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_8_gram1371_run16 := by decide +kernel

private theorem box17503_8_gram1371_run : box17503_8_gram1369_right.bind (run row17503Orientation.signs 18 0x80949052928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031) = box17503_8_gram1371_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80949052928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031 box17503_8_gram1371_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80949052928595a3a943a9819381438140819041 box17503_8_gram1371_run8_eq (box17503_8_gram1371_run16_eq))

def box17503_8_gram1371 : Tree 11 := .close 18 0x80949052928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031
private theorem box17503_8_gram1371_checked : box17503_8_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1369_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1371_run (by decide +kernel)

def box17503_8_gram1369 : Tree 11 := .split 1 0xa285 1 8 (112424931593711) box17503_8_gram1370 box17503_8_gram1371
private theorem box17503_8_gram1369_checked : box17503_8_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1365_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1369_run box17503_8_gram1369_left_eq box17503_8_gram1369_right_eq box17503_8_gram1370_checked box17503_8_gram1371_checked

def box17503_8_gram1365 : Tree 11 := .split 6 0x82a0a28582a050a440a1a041 8 10 (-59235188271883) box17503_8_gram1366 box17503_8_gram1369
private theorem box17503_8_gram1365_checked : box17503_8_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1359_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1365_run box17503_8_gram1365_left_eq box17503_8_gram1365_right_eq box17503_8_gram1366_checked box17503_8_gram1369_checked

def box17503_8_gram1359 : Tree 11 := .split 2 0xa0818031 1 10 (185463671228634) box17503_8_gram1360 box17503_8_gram1365
private theorem box17503_8_gram1359_checked : box17503_8_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1358_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1359_run box17503_8_gram1359_left_eq box17503_8_gram1359_right_eq box17503_8_gram1360_checked box17503_8_gram1365_checked

private def box17503_8_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1358_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1372_run0 : Option (Grid 11) := box17503_8_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1372_run0_eq : (box17503_8_gram1358_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1372_run0 := by decide +kernel

private theorem box17503_8_gram1372_run : box17503_8_gram1358_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1372_run0 :=
  box17503_8_gram1372_run0_eq

private def box17503_8_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1372_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1372_left : Option (Grid 11) := box17503_8_gram1372_leftRows.map Grid.ofRows
private theorem box17503_8_gram1372_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1372_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1372_left := by decide +kernel

private def box17503_8_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1372_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1372_right : Option (Grid 11) := box17503_8_gram1372_rightRows.map Grid.ofRows
private theorem box17503_8_gram1372_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1372_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1372_right := by decide +kernel

private def box17503_8_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1372_left.bind (run row17503Orientation.signs 6 0x91a451a454a151a851a440a1))).map Grid.toRows)
private def box17503_8_gram1373_run0 : Option (Grid 11) := box17503_8_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1373_run0_eq : (box17503_8_gram1372_left.bind (run row17503Orientation.signs 6 0x91a451a454a151a851a440a1)) = box17503_8_gram1373_run0 := by decide +kernel

private theorem box17503_8_gram1373_run : box17503_8_gram1372_left.bind (run row17503Orientation.signs 6 0x91a451a454a151a851a440a1) = box17503_8_gram1373_run0 :=
  box17503_8_gram1373_run0_eq

private def box17503_8_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1373_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1373_left : Option (Grid 11) := box17503_8_gram1373_leftRows.map Grid.ofRows
private theorem box17503_8_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1373_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1373_left := by decide +kernel

private def box17503_8_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1373_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1373_right : Option (Grid 11) := box17503_8_gram1373_rightRows.map Grid.ofRows
private theorem box17503_8_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1373_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1373_right := by decide +kernel

private def box17503_8_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1373_left.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a37153a891a851a891a4718387a1a981a381))).map Grid.toRows)
private def box17503_8_gram1374_run0 : Option (Grid 11) := box17503_8_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1374_run0_eq : (box17503_8_gram1373_left.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a37153a891a851a891a4718387a1a981a381)) = box17503_8_gram1374_run0 := by decide +kernel

private def box17503_8_gram1374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1374_run0.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a371))).map Grid.toRows)
private def box17503_8_gram1374_run8 : Option (Grid 11) := box17503_8_gram1374_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1374_run8_eq : (box17503_8_gram1374_run0.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a371)) = box17503_8_gram1374_run8 := by decide +kernel

private def box17503_8_gram1374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1374_run8.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1))).map Grid.toRows)
private def box17503_8_gram1374_run16 : Option (Grid 11) := box17503_8_gram1374_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1374_run16_eq : (box17503_8_gram1374_run8.bind (run row17503Orientation.signs 8 0x93a8a943438184a1a981938184a591a454a1)) = box17503_8_gram1374_run16 := by decide +kernel

private def box17503_8_gram1374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1374_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_8_gram1374_run24 : Option (Grid 11) := box17503_8_gram1374_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1374_run24_eq : (box17503_8_gram1374_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_8_gram1374_run24 := by decide +kernel

private theorem box17503_8_gram1374_run : box17503_8_gram1373_left.bind (run row17503Orientation.signs 25 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a37153a891a851a891a4718387a1a981a381) = box17503_8_gram1374_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a37153a891a851a891a4718387a1a981a381 box17503_8_gram1374_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a371 box17503_8_gram1374_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a943438184a1a981938184a591a454a1 box17503_8_gram1374_run16_eq (box17503_8_gram1374_run24_eq)))

private def box17503_8_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1374_run24 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1374_left : Option (Grid 11) := box17503_8_gram1374_leftRows.map Grid.ofRows
private theorem box17503_8_gram1374_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1374_run24 0 0 1 8 (136899671002453) false = box17503_8_gram1374_left := by decide +kernel

private def box17503_8_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1374_run24 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1374_right : Option (Grid 11) := box17503_8_gram1374_rightRows.map Grid.ofRows
private theorem box17503_8_gram1374_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1374_run24 0 0 1 8 (136899671002453) true = box17503_8_gram1374_right := by decide +kernel

private def box17503_8_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1374_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a850a895a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1375_run0 : Option (Grid 11) := box17503_8_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1375_run0_eq : (box17503_8_gram1374_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a850a895a3a94384a1a3814381a0818031)) = box17503_8_gram1375_run0 := by decide +kernel

private def box17503_8_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1375_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a8))).map Grid.toRows)
private def box17503_8_gram1375_run8 : Option (Grid 11) := box17503_8_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1375_run8_eq : (box17503_8_gram1375_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a8)) = box17503_8_gram1375_run8 := by decide +kernel

private def box17503_8_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1375_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a9))).map Grid.toRows)
private def box17503_8_gram1375_run16 : Option (Grid 11) := box17503_8_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1375_run16_eq : (box17503_8_gram1375_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0213032a9)) = box17503_8_gram1375_run16 := by decide +kernel

private def box17503_8_gram1375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1375_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram1375_run24 : Option (Grid 11) := box17503_8_gram1375_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1375_run24_eq : (box17503_8_gram1375_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram1375_run24 := by decide +kernel

private theorem box17503_8_gram1375_run : box17503_8_gram1374_left.bind (run row17503Orientation.signs 26 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a850a895a3a94384a1a3814381a0818031) = box17503_8_gram1375_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a850a895a3a94384a1a3814381a0818031 box17503_8_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a8 box17503_8_gram1375_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921988295a285928591a482a0213032a9 box17503_8_gram1375_run16_eq (box17503_8_gram1375_run24_eq)))

def box17503_8_gram1375 : Tree 11 := .close 26 0x321032a921988295a285928591a482a0213032a995a893a8a285a943438182a0a25093a850a895a3a94384a1a3814381a0818031
private theorem box17503_8_gram1375_checked : box17503_8_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1374_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1375_run (by decide +kernel)

private def box17503_8_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1374_right.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a94387a184a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_8_gram1376_run0 : Option (Grid 11) := box17503_8_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run0_eq : (box17503_8_gram1374_right.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a94387a184a140a1a3814381a08190318031)) = box17503_8_gram1376_run0 := by decide +kernel

private def box17503_8_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run0.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a943))).map Grid.toRows)
private def box17503_8_gram1376_run8 : Option (Grid 11) := box17503_8_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run8_eq : (box17503_8_gram1376_run0.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a943)) = box17503_8_gram1376_run8 := by decide +kernel

private def box17503_8_gram1376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run8.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a8))).map Grid.toRows)
private def box17503_8_gram1376_run16 : Option (Grid 11) := box17503_8_gram1376_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run16_eq : (box17503_8_gram1376_run8.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a8)) = box17503_8_gram1376_run16 := by decide +kernel

private def box17503_8_gram1376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run16.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183))).map Grid.toRows)
private def box17503_8_gram1376_run24 : Option (Grid 11) := box17503_8_gram1376_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run24_eq : (box17503_8_gram1376_run16.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183)) = box17503_8_gram1376_run24 := by decide +kernel

private def box17503_8_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run24.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a9))).map Grid.toRows)
private def box17503_8_gram1376_run32 : Option (Grid 11) := box17503_8_gram1376_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run32_eq : (box17503_8_gram1376_run24.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a9)) = box17503_8_gram1376_run32 := by decide +kernel

private def box17503_8_gram1376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run32.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a943))).map Grid.toRows)
private def box17503_8_gram1376_run40 : Option (Grid 11) := box17503_8_gram1376_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run40_eq : (box17503_8_gram1376_run32.bind (run row17503Orientation.signs 8 0x824042308420432032a84098429682a5a28592a3a293a943)) = box17503_8_gram1376_run40 := by decide +kernel

private def box17503_8_gram1376_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1376_run40.bind (run row17503Orientation.signs 4 0x8240423084204320))).map Grid.toRows)
private def box17503_8_gram1376_run48 : Option (Grid 11) := box17503_8_gram1376_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1376_run48_eq : (box17503_8_gram1376_run40.bind (run row17503Orientation.signs 4 0x8240423084204320)) = box17503_8_gram1376_run48 := by decide +kernel

private theorem box17503_8_gram1376_run : box17503_8_gram1374_right.bind (run row17503Orientation.signs 52 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a94387a184a140a1a3814381a08190318031) = box17503_8_gram1376_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a94387a184a140a1a3814381a08190318031 box17503_8_gram1376_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a943 box17503_8_gram1376_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a8 box17503_8_gram1376_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183 box17503_8_gram1376_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a9 box17503_8_gram1376_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x824042308420432032a84098429682a5a28592a3a293a943 box17503_8_gram1376_run40_eq (box17503_8_gram1376_run48_eq))))))

def box17503_8_gram1376 : Tree 11 := .close 52 0x824042308420432032a84098429682a5a28592a3a293a9439052a371425182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a851a487a395a354a37183a94387a184a140a1a3814381a08190318031
private theorem box17503_8_gram1376_checked : box17503_8_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1374_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1376_run (by decide +kernel)

def box17503_8_gram1374 : Tree 11 := .split 25 0x93a8a943438184a1a981938184a591a454a1a98191a451a4504354a1a9814381a37153a891a851a891a4718387a1a981a381 1 8 (136899671002453) box17503_8_gram1375 box17503_8_gram1376
private theorem box17503_8_gram1374_checked : box17503_8_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1373_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1374_run box17503_8_gram1374_left_eq box17503_8_gram1374_right_eq box17503_8_gram1375_checked box17503_8_gram1376_checked

private def box17503_8_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1373_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1))).map Grid.toRows)
private def box17503_8_gram1377_run0 : Option (Grid 11) := box17503_8_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1377_run0_eq : (box17503_8_gram1373_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1)) = box17503_8_gram1377_run0 := by decide +kernel

private theorem box17503_8_gram1377_run : box17503_8_gram1373_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1) = box17503_8_gram1377_run0 :=
  box17503_8_gram1377_run0_eq

private def box17503_8_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1377_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1377_left : Option (Grid 11) := box17503_8_gram1377_leftRows.map Grid.ofRows
private theorem box17503_8_gram1377_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1377_run0 0 0 1 8 (136899671002453) false = box17503_8_gram1377_left := by decide +kernel

private def box17503_8_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1377_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1377_right : Option (Grid 11) := box17503_8_gram1377_rightRows.map Grid.ofRows
private theorem box17503_8_gram1377_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1377_run0 0 0 1 8 (136899671002453) true = box17503_8_gram1377_right := by decide +kernel

private def box17503_8_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1377_left.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1378_run0 : Option (Grid 11) := box17503_8_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run0_eq : (box17503_8_gram1377_left.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184908384a1a3819381a0818031)) = box17503_8_gram1378_run0 := by decide +kernel

private def box17503_8_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1378_run0.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1378_run8 : Option (Grid 11) := box17503_8_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run8_eq : (box17503_8_gram1378_run0.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a8)) = box17503_8_gram1378_run8 := by decide +kernel

private def box17503_8_gram1378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1378_run8.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a9439543))).map Grid.toRows)
private def box17503_8_gram1378_run16 : Option (Grid 11) := box17503_8_gram1378_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run16_eq : (box17503_8_gram1378_run8.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a9439543)) = box17503_8_gram1378_run16 := by decide +kernel

private def box17503_8_gram1378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1378_run16.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052))).map Grid.toRows)
private def box17503_8_gram1378_run24 : Option (Grid 11) := box17503_8_gram1378_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run24_eq : (box17503_8_gram1378_run16.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052)) = box17503_8_gram1378_run24 := by decide +kernel

private def box17503_8_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1378_run24.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a9))).map Grid.toRows)
private def box17503_8_gram1378_run32 : Option (Grid 11) := box17503_8_gram1378_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run32_eq : (box17503_8_gram1378_run24.bind (run row17503Orientation.signs 8 0x953292a1a9419521918032402130a920432032a9)) = box17503_8_gram1378_run32 := by decide +kernel

private def box17503_8_gram1378_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1378_run32.bind (run row17503Orientation.signs 2 0x953292a1))).map Grid.toRows)
private def box17503_8_gram1378_run40 : Option (Grid 11) := box17503_8_gram1378_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1378_run40_eq : (box17503_8_gram1378_run32.bind (run row17503Orientation.signs 2 0x953292a1)) = box17503_8_gram1378_run40 := by decide +kernel

private theorem box17503_8_gram1378_run : box17503_8_gram1377_left.bind (run row17503Orientation.signs 42 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184908384a1a3819381a0818031) = box17503_8_gram1378_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184908384a1a3819381a0818031 box17503_8_gram1378_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a8 box17503_8_gram1378_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a9439543 box17503_8_gram1378_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052 box17503_8_gram1378_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x953292a1a9419521918032402130a920432032a9 box17503_8_gram1378_run32_eq (box17503_8_gram1378_run40_eq)))))

def box17503_8_gram1378 : Tree 11 := .close 42 0x953292a1a9419521918032402130a920432032a993a832a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184908384a1a3819381a0818031
private theorem box17503_8_gram1378_checked : box17503_8_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1377_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1378_run (by decide +kernel)

private def box17503_8_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1377_right.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1379_run0 : Option (Grid 11) := box17503_8_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1379_run0_eq : (box17503_8_gram1377_right.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8a94384a1a981a38193814381a0818031)) = box17503_8_gram1379_run0 := by decide +kernel

private def box17503_8_gram1379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1379_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8))).map Grid.toRows)
private def box17503_8_gram1379_run8 : Option (Grid 11) := box17503_8_gram1379_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1379_run8_eq : (box17503_8_gram1379_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8)) = box17503_8_gram1379_run8 := by decide +kernel

private def box17503_8_gram1379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1379_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a285))).map Grid.toRows)
private def box17503_8_gram1379_run16 : Option (Grid 11) := box17503_8_gram1379_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1379_run16_eq : (box17503_8_gram1379_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a285)) = box17503_8_gram1379_run16 := by decide +kernel

private def box17503_8_gram1379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1379_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_8_gram1379_run24 : Option (Grid 11) := box17503_8_gram1379_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1379_run24_eq : (box17503_8_gram1379_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_8_gram1379_run24 := by decide +kernel

private theorem box17503_8_gram1379_run : box17503_8_gram1377_right.bind (run row17503Orientation.signs 26 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8a94384a1a981a38193814381a0818031) = box17503_8_gram1379_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8a94384a1a981a38193814381a0818031 box17503_8_gram1379_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8 box17503_8_gram1379_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921988295a285928582a095a893a8a285 box17503_8_gram1379_run16_eq (box17503_8_gram1379_run24_eq)))

def box17503_8_gram1379 : Tree 11 := .close 26 0x312032a921988295a285928582a095a893a8a28591a495a3a943438182a093a853a891a8a94384a1a981a38193814381a0818031
private theorem box17503_8_gram1379_checked : box17503_8_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1377_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1379_run (by decide +kernel)

def box17503_8_gram1377 : Tree 11 := .split 5 0x91a4a981a25151a884a1 1 8 (136899671002453) box17503_8_gram1378 box17503_8_gram1379
private theorem box17503_8_gram1377_checked : box17503_8_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1373_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1377_run box17503_8_gram1377_left_eq box17503_8_gram1377_right_eq box17503_8_gram1378_checked box17503_8_gram1379_checked

def box17503_8_gram1373 : Tree 11 := .split 6 0x91a451a454a151a851a440a1 8 10 (-59235188271883) box17503_8_gram1374 box17503_8_gram1377
private theorem box17503_8_gram1373_checked : box17503_8_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1372_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1373_run box17503_8_gram1373_left_eq box17503_8_gram1373_right_eq box17503_8_gram1374_checked box17503_8_gram1377_checked

private def box17503_8_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1372_right.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3718387a184a140a1a981a381a041a031))).map Grid.toRows)
private def box17503_8_gram1380_run0 : Option (Grid 11) := box17503_8_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1380_run0_eq : (box17503_8_gram1372_right.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3718387a184a140a1a981a381a041a031)) = box17503_8_gram1380_run0 := by decide +kernel

private def box17503_8_gram1380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_run0.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3))).map Grid.toRows)
private def box17503_8_gram1380_run8 : Option (Grid 11) := box17503_8_gram1380_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1380_run8_eq : (box17503_8_gram1380_run0.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3)) = box17503_8_gram1380_run8 := by decide +kernel

private def box17503_8_gram1380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_run8.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381))).map Grid.toRows)
private def box17503_8_gram1380_run16 : Option (Grid 11) := box17503_8_gram1380_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1380_run16_eq : (box17503_8_gram1380_run8.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381)) = box17503_8_gram1380_run16 := by decide +kernel

private def box17503_8_gram1380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_run16.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371))).map Grid.toRows)
private def box17503_8_gram1380_run24 : Option (Grid 11) := box17503_8_gram1380_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1380_run24_eq : (box17503_8_gram1380_run16.bind (run row17503Orientation.signs 8 0x95a3a943605282a093a850a8a94350439381a371)) = box17503_8_gram1380_run24 := by decide +kernel

private def box17503_8_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_run24.bind (run row17503Orientation.signs 2 0x95a3a943))).map Grid.toRows)
private def box17503_8_gram1380_run32 : Option (Grid 11) := box17503_8_gram1380_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1380_run32_eq : (box17503_8_gram1380_run24.bind (run row17503Orientation.signs 2 0x95a3a943)) = box17503_8_gram1380_run32 := by decide +kernel

private theorem box17503_8_gram1380_run : box17503_8_gram1372_right.bind (run row17503Orientation.signs 34 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3718387a184a140a1a981a381a041a031) = box17503_8_gram1380_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3718387a184a140a1a981a381a041a031 box17503_8_gram1380_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3 box17503_8_gram1380_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381 box17503_8_gram1380_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x95a3a943605282a093a850a8a94350439381a371 box17503_8_gram1380_run24_eq (box17503_8_gram1380_run32_eq))))

private def box17503_8_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1380_run32 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1380_left : Option (Grid 11) := box17503_8_gram1380_leftRows.map Grid.ofRows
private theorem box17503_8_gram1380_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1380_run32 0 0 8 10 (-59235188271883) false = box17503_8_gram1380_left := by decide +kernel

private def box17503_8_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1380_run32 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1380_right : Option (Grid 11) := box17503_8_gram1380_rightRows.map Grid.ofRows
private theorem box17503_8_gram1380_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1380_run32 0 0 8 10 (-59235188271883) true = box17503_8_gram1380_right := by decide +kernel

private def box17503_8_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_left.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a850a886a7a285718387a184a140a1a081))).map Grid.toRows)
private def box17503_8_gram1381_run0 : Option (Grid 11) := box17503_8_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1381_run0_eq : (box17503_8_gram1380_left.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a850a886a7a285718387a184a140a1a081)) = box17503_8_gram1381_run0 := by decide +kernel

private def box17503_8_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1381_run0.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a8))).map Grid.toRows)
private def box17503_8_gram1381_run8 : Option (Grid 11) := box17503_8_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1381_run8_eq : (box17503_8_gram1381_run0.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a8)) = box17503_8_gram1381_run8 := by decide +kernel

private def box17503_8_gram1381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1381_run8.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381))).map Grid.toRows)
private def box17503_8_gram1381_run16 : Option (Grid 11) := box17503_8_gram1381_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1381_run16_eq : (box17503_8_gram1381_run8.bind (run row17503Orientation.signs 8 0x905250424251903195a893a84296928591a454a3a9434381)) = box17503_8_gram1381_run16 := by decide +kernel

private def box17503_8_gram1381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1381_run16.bind (run row17503Orientation.signs 4 0x9052504242519031))).map Grid.toRows)
private def box17503_8_gram1381_run24 : Option (Grid 11) := box17503_8_gram1381_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1381_run24_eq : (box17503_8_gram1381_run16.bind (run row17503Orientation.signs 4 0x9052504242519031)) = box17503_8_gram1381_run24 := by decide +kernel

private theorem box17503_8_gram1381_run : box17503_8_gram1380_left.bind (run row17503Orientation.signs 28 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a850a886a7a285718387a184a140a1a081) = box17503_8_gram1381_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a850a886a7a285718387a184a140a1a081 box17503_8_gram1381_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a8 box17503_8_gram1381_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905250424251903195a893a84296928591a454a3a9434381 box17503_8_gram1381_run16_eq (box17503_8_gram1381_run24_eq)))

def box17503_8_gram1381 : Tree 11 := .close 28 0x905250424251903195a893a84296928591a454a3a9434381a37182a0648095a893a853a891a851a850a886a7a285718387a184a140a1a081
private theorem box17503_8_gram1381_checked : box17503_8_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1380_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1381_run (by decide +kernel)

private def box17503_8_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1380_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a095a893a8a28582a0a28584a184a082a0))).map Grid.toRows)
private def box17503_8_gram1382_run0 : Option (Grid 11) := box17503_8_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1382_run0_eq : (box17503_8_gram1380_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a095a893a8a28582a0a28584a184a082a0)) = box17503_8_gram1382_run0 := by decide +kernel

private def box17503_8_gram1382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1382_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a0))).map Grid.toRows)
private def box17503_8_gram1382_run8 : Option (Grid 11) := box17503_8_gram1382_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1382_run8_eq : (box17503_8_gram1382_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a0)) = box17503_8_gram1382_run8 := by decide +kernel

private def box17503_8_gram1382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1382_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a9434381849091809130))).map Grid.toRows)
private def box17503_8_gram1382_run16 : Option (Grid 11) := box17503_8_gram1382_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1382_run16_eq : (box17503_8_gram1382_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2982198829591a495a392a3a9434381849091809130)) = box17503_8_gram1382_run16 := by decide +kernel

private def box17503_8_gram1382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1382_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a8a29821988295))).map Grid.toRows)
private def box17503_8_gram1382_run24 : Option (Grid 11) := box17503_8_gram1382_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1382_run24_eq : (box17503_8_gram1382_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a8a29821988295)) = box17503_8_gram1382_run24 := by decide +kernel

private theorem box17503_8_gram1382_run : box17503_8_gram1380_right.bind (run row17503Orientation.signs 31 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a095a893a8a28582a0a28584a184a082a0) = box17503_8_gram1382_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a095a893a8a28582a0a28584a184a082a0 box17503_8_gram1382_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a0 box17503_8_gram1382_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a2982198829591a495a392a3a9434381849091809130 box17503_8_gram1382_run16_eq (box17503_8_gram1382_run24_eq)))

def box17503_8_gram1382 : Tree 11 := .close 31 0x321032a921a993a8a2982198829591a495a392a3a94343818490918091309052903195a8a285928591a4a94382a095a893a8a28582a0a28584a184a082a0
private theorem box17503_8_gram1382_checked : box17503_8_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1380_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1382_run (by decide +kernel)

def box17503_8_gram1380 : Tree 11 := .split 34 0x95a3a943605282a093a850a8a94350439381a371a271a94153a891a454a3718354a14381a371a94184a053a891a891a451a487a3718387a184a140a1a981a381a041a031 8 10 (-59235188271883) box17503_8_gram1381 box17503_8_gram1382
private theorem box17503_8_gram1380_checked : box17503_8_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1372_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1380_run box17503_8_gram1380_left_eq box17503_8_gram1380_right_eq box17503_8_gram1381_checked box17503_8_gram1382_checked

def box17503_8_gram1372 : Tree 11 := .split 1 0x8031 1 10 (185463671228634) box17503_8_gram1373 box17503_8_gram1380
private theorem box17503_8_gram1372_checked : box17503_8_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1358_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1372_run box17503_8_gram1372_left_eq box17503_8_gram1372_right_eq box17503_8_gram1373_checked box17503_8_gram1380_checked

def box17503_8_gram1358 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1359 box17503_8_gram1372
theorem box17503_8_gram1358_checked : box17503_8_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1358_run box17503_8_gram1358_left_eq box17503_8_gram1358_right_eq box17503_8_gram1359_checked box17503_8_gram1372_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

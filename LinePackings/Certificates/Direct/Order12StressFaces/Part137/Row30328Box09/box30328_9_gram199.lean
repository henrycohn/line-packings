module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram198_left.bind (run row30328Orientation.signs 2 0x61206052))).map Grid.toRows)
private def box30328_9_gram199_run0 : Option (Grid 12) := box30328_9_gram199_run0Rows.map Grid.ofRows
private theorem box30328_9_gram199_run0_eq : (box30328_9_gram198_left.bind (run row30328Orientation.signs 2 0x61206052)) = box30328_9_gram199_run0 := by decide +kernel

private theorem box30328_9_gram199_run : box30328_9_gram198_left.bind (run row30328Orientation.signs 2 0x61206052) = box30328_9_gram199_run0 :=
  box30328_9_gram199_run0_eq

private def box30328_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram199_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram199_left : Option (Grid 12) := box30328_9_gram199_leftRows.map Grid.ofRows
private theorem box30328_9_gram199_left_eq : splitChild? row30328Orientation.signs box30328_9_gram199_run0 0 0 0 7 (88640651402743) false = box30328_9_gram199_left := by decide +kernel

private def box30328_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram199_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram199_right : Option (Grid 12) := box30328_9_gram199_rightRows.map Grid.ofRows
private theorem box30328_9_gram199_right_eq : splitChild? row30328Orientation.signs box30328_9_gram199_run0 0 0 0 7 (88640651402743) true = box30328_9_gram199_right := by decide +kernel

private theorem box30328_9_gram200_run : box30328_9_gram199_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram199_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram199_left

private def box30328_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram199_left 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram200_left : Option (Grid 12) := box30328_9_gram200_leftRows.map Grid.ofRows
private theorem box30328_9_gram200_left_eq : splitChild? row30328Orientation.signs box30328_9_gram199_left 0 0 5 7 (-138566248743382) false = box30328_9_gram200_left := by decide +kernel

private def box30328_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram199_left 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram200_right : Option (Grid 12) := box30328_9_gram200_rightRows.map Grid.ofRows
private theorem box30328_9_gram200_right_eq : splitChild? row30328Orientation.signs box30328_9_gram199_left 0 0 5 7 (-138566248743382) true = box30328_9_gram200_right := by decide +kernel

private def box30328_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram200_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram201_run0 : Option (Grid 12) := box30328_9_gram201_run0Rows.map Grid.ofRows
private theorem box30328_9_gram201_run0_eq : (box30328_9_gram200_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram201_run0 := by decide +kernel

private theorem box30328_9_gram201_run : box30328_9_gram200_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram201_run0 :=
  box30328_9_gram201_run0_eq

private def box30328_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram201_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram201_left : Option (Grid 12) := box30328_9_gram201_leftRows.map Grid.ofRows
private theorem box30328_9_gram201_left_eq : splitChild? row30328Orientation.signs box30328_9_gram201_run0 0 0 0 5 (170536739292046) false = box30328_9_gram201_left := by decide +kernel

private def box30328_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram201_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram201_right : Option (Grid 12) := box30328_9_gram201_rightRows.map Grid.ofRows
private theorem box30328_9_gram201_right_eq : splitChild? row30328Orientation.signs box30328_9_gram201_run0 0 0 0 5 (170536739292046) true = box30328_9_gram201_right := by decide +kernel

private def box30328_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram201_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0531063b8a2b58675b3a26572a3723172a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_9_gram202_run0 : Option (Grid 12) := box30328_9_gram202_run0Rows.map Grid.ofRows
private theorem box30328_9_gram202_run0_eq : (box30328_9_gram201_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0531063b8a2b58675b3a26572a3723172a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_9_gram202_run0 := by decide +kernel

private def box30328_9_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram202_run0.bind (run row30328Orientation.signs 12 0x6583865365726372537276b053a072a032a0531063b8a2b5))).map Grid.toRows)
private def box30328_9_gram202_run32 : Option (Grid 12) := box30328_9_gram202_run32Rows.map Grid.ofRows
private theorem box30328_9_gram202_run32_eq : (box30328_9_gram202_run0.bind (run row30328Orientation.signs 12 0x6583865365726372537276b053a072a032a0531063b8a2b5)) = box30328_9_gram202_run32 := by decide +kernel

private theorem box30328_9_gram202_run : box30328_9_gram201_left.bind (run row30328Orientation.signs 44 0x6583865365726372537276b053a072a032a0531063b8a2b58675b3a26572a3723172a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_9_gram202_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x6583865365726372537276b053a072a032a0531063b8a2b58675b3a26572a3723172a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_9_gram202_run0_eq (box30328_9_gram202_run32_eq)

def box30328_9_gram202 : Tree 12 := .close 44 0x6583865365726372537276b053a072a032a0531063b8a2b58675b3a26572a3723172a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_9_gram202_checked : box30328_9_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram201_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram202_run (by decide +kernel)

private def box30328_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram201_right.bind (run row30328Orientation.signs 32 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a152b2a12150))).map Grid.toRows)
private def box30328_9_gram203_run0 : Option (Grid 12) := box30328_9_gram203_run0Rows.map Grid.ofRows
private theorem box30328_9_gram203_run0_eq : (box30328_9_gram201_right.bind (run row30328Orientation.signs 32 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a152b2a12150)) = box30328_9_gram203_run0 := by decide +kernel

private def box30328_9_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram203_run0.bind (run row30328Orientation.signs 21 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a5))).map Grid.toRows)
private def box30328_9_gram203_run32 : Option (Grid 12) := box30328_9_gram203_run32Rows.map Grid.ofRows
private theorem box30328_9_gram203_run32_eq : (box30328_9_gram203_run0.bind (run row30328Orientation.signs 21 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a5)) = box30328_9_gram203_run32 := by decide +kernel

private theorem box30328_9_gram203_run : box30328_9_gram201_right.bind (run row30328Orientation.signs 53 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a152b2a12150) = box30328_9_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a152b2a12150 box30328_9_gram203_run0_eq (box30328_9_gram203_run32_eq)

def box30328_9_gram203 : Tree 12 := .close 53 0x658386536372653272a032a0531063b88673a372a072a051a1b072a032a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a152b2a12150
private theorem box30328_9_gram203_checked : box30328_9_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram203_run (by decide +kernel)

def box30328_9_gram201 : Tree 12 := .split 1 0xba75 0 5 (170536739292046) box30328_9_gram202 box30328_9_gram203
private theorem box30328_9_gram201_checked : box30328_9_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram201_run box30328_9_gram201_left_eq box30328_9_gram201_right_eq box30328_9_gram202_checked box30328_9_gram203_checked

private def box30328_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram200_right.bind (run row30328Orientation.signs 5 0x72a065b7b3a7a0b5ba75))).map Grid.toRows)
private def box30328_9_gram204_run0 : Option (Grid 12) := box30328_9_gram204_run0Rows.map Grid.ofRows
private theorem box30328_9_gram204_run0_eq : (box30328_9_gram200_right.bind (run row30328Orientation.signs 5 0x72a065b7b3a7a0b5ba75)) = box30328_9_gram204_run0 := by decide +kernel

private theorem box30328_9_gram204_run : box30328_9_gram200_right.bind (run row30328Orientation.signs 5 0x72a065b7b3a7a0b5ba75) = box30328_9_gram204_run0 :=
  box30328_9_gram204_run0_eq

private def box30328_9_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram204_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram204_left : Option (Grid 12) := box30328_9_gram204_leftRows.map Grid.ofRows
private theorem box30328_9_gram204_left_eq : splitChild? row30328Orientation.signs box30328_9_gram204_run0 0 0 0 5 (170536739292046) false = box30328_9_gram204_left := by decide +kernel

private def box30328_9_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram204_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram204_right : Option (Grid 12) := box30328_9_gram204_rightRows.map Grid.ofRows
private theorem box30328_9_gram204_right_eq : splitChild? row30328Orientation.signs box30328_9_gram204_run0 0 0 0 5 (170536739292046) true = box30328_9_gram204_right := by decide +kernel

private def box30328_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram204_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_9_gram205_run0 : Option (Grid 12) := box30328_9_gram205_run0Rows.map Grid.ofRows
private theorem box30328_9_gram205_run0_eq : (box30328_9_gram204_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150)) = box30328_9_gram205_run0 := by decide +kernel

private theorem box30328_9_gram205_run : box30328_9_gram204_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150) = box30328_9_gram205_run0 :=
  box30328_9_gram205_run0_eq

def box30328_9_gram205 : Tree 12 := .close 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_9_gram205_checked : box30328_9_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram204_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram205_run (by decide +kernel)

private def box30328_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram204_right.bind (run row30328Orientation.signs 32 0x76507620652060b880b6807386536572637253726072b052b271b071327071205310721063b872b5b1a571a586758765b3a26572a372a1723172b271327065207120721072b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_9_gram206_run0 : Option (Grid 12) := box30328_9_gram206_run0Rows.map Grid.ofRows
private theorem box30328_9_gram206_run0_eq : (box30328_9_gram204_right.bind (run row30328Orientation.signs 32 0x76507620652060b880b6807386536572637253726072b052b271b071327071205310721063b872b5b1a571a586758765b3a26572a372a1723172b271327065207120721072b571a5a152b0526052b2512150)) = box30328_9_gram206_run0 := by decide +kernel

private def box30328_9_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram206_run0.bind (run row30328Orientation.signs 9 0x76507620652060b880b68073865365726372))).map Grid.toRows)
private def box30328_9_gram206_run32 : Option (Grid 12) := box30328_9_gram206_run32Rows.map Grid.ofRows
private theorem box30328_9_gram206_run32_eq : (box30328_9_gram206_run0.bind (run row30328Orientation.signs 9 0x76507620652060b880b68073865365726372)) = box30328_9_gram206_run32 := by decide +kernel

private theorem box30328_9_gram206_run : box30328_9_gram204_right.bind (run row30328Orientation.signs 41 0x76507620652060b880b6807386536572637253726072b052b271b071327071205310721063b872b5b1a571a586758765b3a26572a372a1723172b271327065207120721072b571a5a152b0526052b2512150) = box30328_9_gram206_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x76507620652060b880b6807386536572637253726072b052b271b071327071205310721063b872b5b1a571a586758765b3a26572a372a1723172b271327065207120721072b571a5a152b0526052b2512150 box30328_9_gram206_run0_eq (box30328_9_gram206_run32_eq)

def box30328_9_gram206 : Tree 12 := .close 41 0x76507620652060b880b6807386536572637253726072b052b271b071327071205310721063b872b5b1a571a586758765b3a26572a372a1723172b271327065207120721072b571a5a152b0526052b2512150
private theorem box30328_9_gram206_checked : box30328_9_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram206_run (by decide +kernel)

def box30328_9_gram204 : Tree 12 := .split 5 0x72a065b7b3a7a0b5ba75 0 5 (170536739292046) box30328_9_gram205 box30328_9_gram206
private theorem box30328_9_gram204_checked : box30328_9_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram204_run box30328_9_gram204_left_eq box30328_9_gram204_right_eq box30328_9_gram205_checked box30328_9_gram206_checked

def box30328_9_gram200 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram201 box30328_9_gram204
private theorem box30328_9_gram200_checked : box30328_9_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram200_run box30328_9_gram200_left_eq box30328_9_gram200_right_eq box30328_9_gram201_checked box30328_9_gram204_checked

private def box30328_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram199_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_9_gram207_run0 : Option (Grid 12) := box30328_9_gram207_run0Rows.map Grid.ofRows
private theorem box30328_9_gram207_run0_eq : (box30328_9_gram199_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_9_gram207_run0 := by decide +kernel

private theorem box30328_9_gram207_run : box30328_9_gram199_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_9_gram207_run0 :=
  box30328_9_gram207_run0_eq

private def box30328_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram207_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram207_left : Option (Grid 12) := box30328_9_gram207_leftRows.map Grid.ofRows
private theorem box30328_9_gram207_left_eq : splitChild? row30328Orientation.signs box30328_9_gram207_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram207_left := by decide +kernel

private def box30328_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram207_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram207_right : Option (Grid 12) := box30328_9_gram207_rightRows.map Grid.ofRows
private theorem box30328_9_gram207_right_eq : splitChild? row30328Orientation.signs box30328_9_gram207_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram207_right := by decide +kernel

private def box30328_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram207_left.bind (run row30328Orientation.signs 16 0xb052b2a0a0b56372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram208_run0 : Option (Grid 12) := box30328_9_gram208_run0Rows.map Grid.ofRows
private theorem box30328_9_gram208_run0_eq : (box30328_9_gram207_left.bind (run row30328Orientation.signs 16 0xb052b2a0a0b56372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_9_gram208_run0 := by decide +kernel

private theorem box30328_9_gram208_run : box30328_9_gram207_left.bind (run row30328Orientation.signs 16 0xb052b2a0a0b56372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_9_gram208_run0 :=
  box30328_9_gram208_run0_eq

private def box30328_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram208_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram208_left : Option (Grid 12) := box30328_9_gram208_leftRows.map Grid.ofRows
private theorem box30328_9_gram208_left_eq : splitChild? row30328Orientation.signs box30328_9_gram208_run0 0 0 0 5 (170536739292046) false = box30328_9_gram208_left := by decide +kernel

private def box30328_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram208_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram208_right : Option (Grid 12) := box30328_9_gram208_rightRows.map Grid.ofRows
private theorem box30328_9_gram208_right_eq : splitChild? row30328Orientation.signs box30328_9_gram208_run0 0 0 0 5 (170536739292046) true = box30328_9_gram208_right := by decide +kernel

private def box30328_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram208_left.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372a17261723172b052b271a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_9_gram209_run0 : Option (Grid 12) := box30328_9_gram209_run0Rows.map Grid.ofRows
private theorem box30328_9_gram209_run0_eq : (box30328_9_gram208_left.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372a17261723172b052b271a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_9_gram209_run0 := by decide +kernel

private def box30328_9_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram209_run0.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372))).map Grid.toRows)
private def box30328_9_gram209_run32 : Option (Grid 12) := box30328_9_gram209_run32Rows.map Grid.ofRows
private theorem box30328_9_gram209_run32_eq : (box30328_9_gram209_run0.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372)) = box30328_9_gram209_run32 := by decide +kernel

private def box30328_9_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram209_run32.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b886738273))).map Grid.toRows)
private def box30328_9_gram209_run64 : Option (Grid 12) := box30328_9_gram209_run64Rows.map Grid.ofRows
private theorem box30328_9_gram209_run64_eq : (box30328_9_gram209_run32.bind (run row30328Orientation.signs 32 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b886738273)) = box30328_9_gram209_run64 := by decide +kernel

private def box30328_9_gram209_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram209_run64.bind (run row30328Orientation.signs 5 0x80b6b086608580738653))).map Grid.toRows)
private def box30328_9_gram209_run96 : Option (Grid 12) := box30328_9_gram209_run96Rows.map Grid.ofRows
private theorem box30328_9_gram209_run96_eq : (box30328_9_gram209_run64.bind (run row30328Orientation.signs 5 0x80b6b086608580738653)) = box30328_9_gram209_run96 := by decide +kernel

private theorem box30328_9_gram209_run : box30328_9_gram208_left.bind (run row30328Orientation.signs 101 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372a17261723172b052b271a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_9_gram209_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372a17261723172b052b271a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150 box30328_9_gram209_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372 box30328_9_gram209_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b886738273 box30328_9_gram209_run64_eq (box30328_9_gram209_run96_eq)))

def box30328_9_gram209 : Tree 12 := .close 101 0x80b6b08660858073865353826572637260728762805265326571b07171b072a032a063b882b6b1a58673a2538253a3726372a172a072b052b271b071a051b3a072a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a05310321063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5a0b5b1a5a372a17261723172b052b271a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150
private theorem box30328_9_gram209_checked : box30328_9_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram209_run (by decide +kernel)

private def box30328_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram208_right.bind (run row30328Orientation.signs 32 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172607272a032a07130a0b5a3723172b052a051a1b071b0b2a072a0637032707120721072b5a0b571a5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_9_gram210_run0 : Option (Grid 12) := box30328_9_gram210_run0Rows.map Grid.ofRows
private theorem box30328_9_gram210_run0_eq : (box30328_9_gram208_right.bind (run row30328Orientation.signs 32 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172607272a032a07130a0b5a3723172b052a051a1b071b0b2a072a0637032707120721072b5a0b571a5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052b2a02150)) = box30328_9_gram210_run0 := by decide +kernel

private def box30328_9_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram210_run0.bind (run row30328Orientation.signs 21 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172))).map Grid.toRows)
private def box30328_9_gram210_run32 : Option (Grid 12) := box30328_9_gram210_run32Rows.map Grid.ofRows
private theorem box30328_9_gram210_run32_eq : (box30328_9_gram210_run0.bind (run row30328Orientation.signs 21 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172)) = box30328_9_gram210_run32 := by decide +kernel

private theorem box30328_9_gram210_run : box30328_9_gram208_right.bind (run row30328Orientation.signs 53 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172607272a032a07130a0b5a3723172b052a051a1b071b0b2a072a0637032707120721072b5a0b571a5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052b2a02150) = box30328_9_gram210_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172607272a032a07130a0b5a3723172b052a051a1b071b0b2a072a0637032707120721072b5a0b571a5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052b2a02150 box30328_9_gram210_run0_eq (box30328_9_gram210_run32_eq)

def box30328_9_gram210 : Tree 12 := .close 53 0x852082b680738653876280526532652063b882b682538670827380738753b31053103210317071303172607272a032a07130a0b5a3723172b052a051a1b071b0b2a072a0637032707120721072b5a0b571a5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052b2a02150
private theorem box30328_9_gram210_checked : box30328_9_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram210_run (by decide +kernel)

def box30328_9_gram208 : Tree 12 := .split 16 0xb052b2a0a0b56372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (170536739292046) box30328_9_gram209 box30328_9_gram210
private theorem box30328_9_gram208_checked : box30328_9_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram208_run box30328_9_gram208_left_eq box30328_9_gram208_right_eq box30328_9_gram209_checked box30328_9_gram210_checked

private def box30328_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram207_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a7a0b5ba75))).map Grid.toRows)
private def box30328_9_gram211_run0 : Option (Grid 12) := box30328_9_gram211_run0Rows.map Grid.ofRows
private theorem box30328_9_gram211_run0_eq : (box30328_9_gram207_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a7a0b5ba75)) = box30328_9_gram211_run0 := by decide +kernel

private theorem box30328_9_gram211_run : box30328_9_gram207_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a7a0b5ba75) = box30328_9_gram211_run0 :=
  box30328_9_gram211_run0_eq

private def box30328_9_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram211_run0 0 0 0 5 (170536739292046) false).map Grid.toRows)
private def box30328_9_gram211_left : Option (Grid 12) := box30328_9_gram211_leftRows.map Grid.ofRows
private theorem box30328_9_gram211_left_eq : splitChild? row30328Orientation.signs box30328_9_gram211_run0 0 0 0 5 (170536739292046) false = box30328_9_gram211_left := by decide +kernel

private def box30328_9_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram211_run0 0 0 0 5 (170536739292046) true).map Grid.toRows)
private def box30328_9_gram211_right : Option (Grid 12) := box30328_9_gram211_rightRows.map Grid.ofRows
private theorem box30328_9_gram211_right_eq : splitChild? row30328Orientation.signs box30328_9_gram211_run0 0 0 0 5 (170536739292046) true = box30328_9_gram211_right := by decide +kernel

private def box30328_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram211_left.bind (run row30328Orientation.signs 8 0x6372327072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_9_gram212_run0 : Option (Grid 12) := box30328_9_gram212_run0Rows.map Grid.ofRows
private theorem box30328_9_gram212_run0_eq : (box30328_9_gram211_left.bind (run row30328Orientation.signs 8 0x6372327072b571a5a152b052b2512150)) = box30328_9_gram212_run0 := by decide +kernel

private theorem box30328_9_gram212_run : box30328_9_gram211_left.bind (run row30328Orientation.signs 8 0x6372327072b571a5a152b052b2512150) = box30328_9_gram212_run0 :=
  box30328_9_gram212_run0_eq

private def box30328_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram212_run0 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram212_left : Option (Grid 12) := box30328_9_gram212_leftRows.map Grid.ofRows
private theorem box30328_9_gram212_left_eq : splitChild? row30328Orientation.signs box30328_9_gram212_run0 0 0 0 7 (100340092529786) false = box30328_9_gram212_left := by decide +kernel

private def box30328_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram212_run0 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram212_right : Option (Grid 12) := box30328_9_gram212_rightRows.map Grid.ofRows
private theorem box30328_9_gram212_right_eq : splitChild? row30328Orientation.signs box30328_9_gram212_run0 0 0 0 7 (100340092529786) true = box30328_9_gram212_right := by decide +kernel

private def box30328_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram212_left.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b7a0b782b6a2b572b58675b27587656572a372b052b271a0513270a150a12071207210a0b772b571a5a172b052b27171207210))).map Grid.toRows)
private def box30328_9_gram213_run0 : Option (Grid 12) := box30328_9_gram213_run0Rows.map Grid.ofRows
private theorem box30328_9_gram213_run0_eq : (box30328_9_gram212_left.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b7a0b782b6a2b572b58675b27587656572a372b052b271a0513270a150a12071207210a0b772b571a5a172b052b27171207210)) = box30328_9_gram213_run0 := by decide +kernel

private theorem box30328_9_gram213_run : box30328_9_gram212_left.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b7a0b782b6a2b572b58675b27587656572a372b052b271a0513270a150a12071207210a0b772b571a5a172b052b27171207210) = box30328_9_gram213_run0 :=
  box30328_9_gram213_run0_eq

def box30328_9_gram213 : Tree 12 := .close 31 0x8752873282a072a032a0a8b7a0b782b6a2b572b58675b27587656572a372b052b271a0513270a150a12071207210a0b772b571a5a172b052b27171207210
private theorem box30328_9_gram213_checked : box30328_9_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram213_run (by decide +kernel)

private def box30328_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram212_right.bind (run row30328Orientation.signs 32 0x65838653653263705310321063b886756572607231706520b31072b5b1a571a5a175a17231726072b052b27172a03270712072b5a0b571a5a172b05272a07120b210b0a7a0b5a073))).map Grid.toRows)
private def box30328_9_gram214_run0 : Option (Grid 12) := box30328_9_gram214_run0Rows.map Grid.ofRows
private theorem box30328_9_gram214_run0_eq : (box30328_9_gram212_right.bind (run row30328Orientation.signs 32 0x65838653653263705310321063b886756572607231706520b31072b5b1a571a5a175a17231726072b052b27172a03270712072b5a0b571a5a172b05272a07120b210b0a7a0b5a073)) = box30328_9_gram214_run0 := by decide +kernel

private def box30328_9_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram214_run0.bind (run row30328Orientation.signs 4 0x6583865365326370))).map Grid.toRows)
private def box30328_9_gram214_run32 : Option (Grid 12) := box30328_9_gram214_run32Rows.map Grid.ofRows
private theorem box30328_9_gram214_run32_eq : (box30328_9_gram214_run0.bind (run row30328Orientation.signs 4 0x6583865365326370)) = box30328_9_gram214_run32 := by decide +kernel

private theorem box30328_9_gram214_run : box30328_9_gram212_right.bind (run row30328Orientation.signs 36 0x65838653653263705310321063b886756572607231706520b31072b5b1a571a5a175a17231726072b052b27172a03270712072b5a0b571a5a172b05272a07120b210b0a7a0b5a073) = box30328_9_gram214_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x65838653653263705310321063b886756572607231706520b31072b5b1a571a5a175a17231726072b052b27172a03270712072b5a0b571a5a172b05272a07120b210b0a7a0b5a073 box30328_9_gram214_run0_eq (box30328_9_gram214_run32_eq)

def box30328_9_gram214 : Tree 12 := .close 36 0x65838653653263705310321063b886756572607231706520b31072b5b1a571a5a175a17231726072b052b27172a03270712072b5a0b571a5a172b05272a07120b210b0a7a0b5a073
private theorem box30328_9_gram214_checked : box30328_9_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram214_run (by decide +kernel)

def box30328_9_gram212 : Tree 12 := .split 8 0x6372327072b571a5a152b052b2512150 0 7 (100340092529786) box30328_9_gram213 box30328_9_gram214
private theorem box30328_9_gram212_checked : box30328_9_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram212_run box30328_9_gram212_left_eq box30328_9_gram212_right_eq box30328_9_gram213_checked box30328_9_gram214_checked

private def box30328_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram211_right.bind (run row30328Orientation.signs 26 0x327072b5a0b571a5b052a1b0b2a0b0a5b052b2a0a0b5b0a56372b0526052b2a072a03270652072b5a0b5b0a5b0526052b2512150))).map Grid.toRows)
private def box30328_9_gram215_run0 : Option (Grid 12) := box30328_9_gram215_run0Rows.map Grid.ofRows
private theorem box30328_9_gram215_run0_eq : (box30328_9_gram211_right.bind (run row30328Orientation.signs 26 0x327072b5a0b571a5b052a1b0b2a0b0a5b052b2a0a0b5b0a56372b0526052b2a072a03270652072b5a0b5b0a5b0526052b2512150)) = box30328_9_gram215_run0 := by decide +kernel

private theorem box30328_9_gram215_run : box30328_9_gram211_right.bind (run row30328Orientation.signs 26 0x327072b5a0b571a5b052a1b0b2a0b0a5b052b2a0a0b5b0a56372b0526052b2a072a03270652072b5a0b5b0a5b0526052b2512150) = box30328_9_gram215_run0 :=
  box30328_9_gram215_run0_eq

private def box30328_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram215_run0 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram215_left : Option (Grid 12) := box30328_9_gram215_leftRows.map Grid.ofRows
private theorem box30328_9_gram215_left_eq : splitChild? row30328Orientation.signs box30328_9_gram215_run0 0 0 0 7 (100340092529786) false = box30328_9_gram215_left := by decide +kernel

private def box30328_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram215_run0 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram215_right : Option (Grid 12) := box30328_9_gram215_rightRows.map Grid.ofRows
private theorem box30328_9_gram215_right_eq : splitChild? row30328Orientation.signs box30328_9_gram215_run0 0 0 0 7 (100340092529786) true = box30328_9_gram215_right := by decide +kernel

private def box30328_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram215_left.bind (run row30328Orientation.signs 26 0x65838673653263705310321063b8867587656572607231707120b310721072b5b1a571a5a1723172b052b27172a0327071207210))).map Grid.toRows)
private def box30328_9_gram216_run0 : Option (Grid 12) := box30328_9_gram216_run0Rows.map Grid.ofRows
private theorem box30328_9_gram216_run0_eq : (box30328_9_gram215_left.bind (run row30328Orientation.signs 26 0x65838673653263705310321063b8867587656572607231707120b310721072b5b1a571a5a1723172b052b27172a0327071207210)) = box30328_9_gram216_run0 := by decide +kernel

private theorem box30328_9_gram216_run : box30328_9_gram215_left.bind (run row30328Orientation.signs 26 0x65838673653263705310321063b8867587656572607231707120b310721072b5b1a571a5a1723172b052b27172a0327071207210) = box30328_9_gram216_run0 :=
  box30328_9_gram216_run0_eq

def box30328_9_gram216 : Tree 12 := .close 26 0x65838673653263705310321063b8867587656572607231707120b310721072b5b1a571a5a1723172b052b27172a0327071207210
private theorem box30328_9_gram216_checked : box30328_9_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram216_run (by decide +kernel)

private def box30328_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram215_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120))).map Grid.toRows)
private def box30328_9_gram217_run0 : Option (Grid 12) := box30328_9_gram217_run0Rows.map Grid.ofRows
private theorem box30328_9_gram217_run0_eq : (box30328_9_gram215_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120)) = box30328_9_gram217_run0 := by decide +kernel

private def box30328_9_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram217_run0.bind (run row30328Orientation.signs 27 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675))).map Grid.toRows)
private def box30328_9_gram217_run32 : Option (Grid 12) := box30328_9_gram217_run32Rows.map Grid.ofRows
private theorem box30328_9_gram217_run32_eq : (box30328_9_gram217_run0.bind (run row30328Orientation.signs 27 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675)) = box30328_9_gram217_run32 := by decide +kernel

private theorem box30328_9_gram217_run : box30328_9_gram215_right.bind (run row30328Orientation.signs 59 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120) = box30328_9_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120 box30328_9_gram217_run0_eq (box30328_9_gram217_run32_eq)

def box30328_9_gram217 : Tree 12 := .close 59 0x765353826532825082305310321063b882b680b6867380736072b05272a0637031707130b31063b8b376a2b572b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120
private theorem box30328_9_gram217_checked : box30328_9_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram217_run (by decide +kernel)

def box30328_9_gram215 : Tree 12 := .split 26 0x327072b5a0b571a5b052a1b0b2a0b0a5b052b2a0a0b5b0a56372b0526052b2a072a03270652072b5a0b5b0a5b0526052b2512150 0 7 (100340092529786) box30328_9_gram216 box30328_9_gram217
private theorem box30328_9_gram215_checked : box30328_9_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram215_run box30328_9_gram215_left_eq box30328_9_gram215_right_eq box30328_9_gram216_checked box30328_9_gram217_checked

def box30328_9_gram211 : Tree 12 := .split 6 0x807372a065b7b3a7a0b5ba75 0 5 (170536739292046) box30328_9_gram212 box30328_9_gram215
private theorem box30328_9_gram211_checked : box30328_9_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram207_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram211_run box30328_9_gram211_left_eq box30328_9_gram211_right_eq box30328_9_gram212_checked box30328_9_gram215_checked

def box30328_9_gram207 : Tree 12 := .split 1 0xa073 5 7 (-138566248743382) box30328_9_gram208 box30328_9_gram211
private theorem box30328_9_gram207_checked : box30328_9_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram207_run box30328_9_gram207_left_eq box30328_9_gram207_right_eq box30328_9_gram208_checked box30328_9_gram211_checked

def box30328_9_gram199 : Tree 12 := .split 2 0x61206052 0 7 (88640651402743) box30328_9_gram200 box30328_9_gram207
theorem box30328_9_gram199_checked : box30328_9_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram199_run box30328_9_gram199_left_eq box30328_9_gram199_right_eq box30328_9_gram200_checked box30328_9_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

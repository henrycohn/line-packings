module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_10_gram205_run : box30328_10_gram204_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram204_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram204_left

private def box30328_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram204_left 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram205_left : Option (Grid 12) := box30328_10_gram205_leftRows.map Grid.ofRows
private theorem box30328_10_gram205_left_eq : splitChild? row30328Orientation.signs box30328_10_gram204_left 0 0 0 7 (89047139133544) false = box30328_10_gram205_left := by decide +kernel

private def box30328_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram204_left 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram205_right : Option (Grid 12) := box30328_10_gram205_rightRows.map Grid.ofRows
private theorem box30328_10_gram205_right_eq : splitChild? row30328Orientation.signs box30328_10_gram204_left 0 0 0 7 (89047139133544) true = box30328_10_gram205_right := by decide +kernel

private theorem box30328_10_gram206_run : box30328_10_gram205_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram205_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram205_left

private def box30328_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram205_left 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram206_left : Option (Grid 12) := box30328_10_gram206_leftRows.map Grid.ofRows
private theorem box30328_10_gram206_left_eq : splitChild? row30328Orientation.signs box30328_10_gram205_left 0 0 5 7 (-139057128377980) false = box30328_10_gram206_left := by decide +kernel

private def box30328_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram205_left 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram206_right : Option (Grid 12) := box30328_10_gram206_rightRows.map Grid.ofRows
private theorem box30328_10_gram206_right_eq : splitChild? row30328Orientation.signs box30328_10_gram205_left 0 0 5 7 (-139057128377980) true = box30328_10_gram206_right := by decide +kernel

private def box30328_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram206_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_10_gram207_run0 : Option (Grid 12) := box30328_10_gram207_run0Rows.map Grid.ofRows
private theorem box30328_10_gram207_run0_eq : (box30328_10_gram206_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_10_gram207_run0 := by decide +kernel

private theorem box30328_10_gram207_run : box30328_10_gram206_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_10_gram207_run0 :=
  box30328_10_gram207_run0_eq

private def box30328_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram207_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram207_left : Option (Grid 12) := box30328_10_gram207_leftRows.map Grid.ofRows
private theorem box30328_10_gram207_left_eq : splitChild? row30328Orientation.signs box30328_10_gram207_run0 0 0 0 5 (170787988178713) false = box30328_10_gram207_left := by decide +kernel

private def box30328_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram207_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram207_right : Option (Grid 12) := box30328_10_gram207_rightRows.map Grid.ofRows
private theorem box30328_10_gram207_right_eq : splitChild? row30328Orientation.signs box30328_10_gram207_run0 0 0 0 5 (170787988178713) true = box30328_10_gram207_right := by decide +kernel

private def box30328_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram207_left.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b586758765b3a26572a372a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b0717120721072b5a0b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_10_gram208_run0 : Option (Grid 12) := box30328_10_gram208_run0Rows.map Grid.ofRows
private theorem box30328_10_gram208_run0_eq : (box30328_10_gram207_left.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b586758765b3a26572a372a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b0717120721072b5a0b571a5b0a5a1b2b2a12150)) = box30328_10_gram208_run0 := by decide +kernel

private def box30328_10_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram208_run0.bind (run row30328Orientation.signs 17 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b5))).map Grid.toRows)
private def box30328_10_gram208_run32 : Option (Grid 12) := box30328_10_gram208_run32Rows.map Grid.ofRows
private theorem box30328_10_gram208_run32_eq : (box30328_10_gram208_run0.bind (run row30328Orientation.signs 17 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b5)) = box30328_10_gram208_run32 := by decide +kernel

private theorem box30328_10_gram208_run : box30328_10_gram207_left.bind (run row30328Orientation.signs 49 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b586758765b3a26572a372a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b0717120721072b5a0b571a5b0a5a1b2b2a12150) = box30328_10_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b586758765b3a26572a372a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b0717120721072b5a0b571a5b0a5a1b2b2a12150 box30328_10_gram208_run0_eq (box30328_10_gram208_run32_eq)

def box30328_10_gram208 : Tree 12 := .close 49 0x8765768365838673657263725372873253a072a032a0873063b853b782b680b6a2b586758765b3a26572a372a0726072b052b271b071a051a1b071b03270b1707210a0b772b571a5a172b052b271b0717120721072b5a0b571a5b0a5a1b2b2a12150
private theorem box30328_10_gram208_checked : box30328_10_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram208_run (by decide +kernel)

private def box30328_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram207_right.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_10_gram209_run0 : Option (Grid 12) := box30328_10_gram209_run0Rows.map Grid.ofRows
private theorem box30328_10_gram209_run0_eq : (box30328_10_gram207_right.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2a12150)) = box30328_10_gram209_run0 := by decide +kernel

private def box30328_10_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram209_run0.bind (run row30328Orientation.signs 26 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a5))).map Grid.toRows)
private def box30328_10_gram209_run32 : Option (Grid 12) := box30328_10_gram209_run32Rows.map Grid.ofRows
private theorem box30328_10_gram209_run32_eq : (box30328_10_gram209_run0.bind (run row30328Orientation.signs 26 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a5)) = box30328_10_gram209_run32 := by decide +kernel

private theorem box30328_10_gram209_run : box30328_10_gram207_right.bind (run row30328Orientation.signs 58 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2a12150) = box30328_10_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2a12150 box30328_10_gram209_run0_eq (box30328_10_gram209_run32_eq)

def box30328_10_gram209 : Tree 12 := .close 58 0x763063b886536572607272a0b3706370b310531063b886736072b052b271b071a051a1b071b072a063703170b31063b8a2b5b1a586758765b3a26572a372a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2a12150
private theorem box30328_10_gram209_checked : box30328_10_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram209_run (by decide +kernel)

def box30328_10_gram207 : Tree 12 := .split 1 0xba75 0 5 (170787988178713) box30328_10_gram208 box30328_10_gram209
private theorem box30328_10_gram207_checked : box30328_10_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram207_run box30328_10_gram207_left_eq box30328_10_gram207_right_eq box30328_10_gram208_checked box30328_10_gram209_checked

private def box30328_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram206_right.bind (run row30328Orientation.signs 4 0x72a065b7a0b5ba75))).map Grid.toRows)
private def box30328_10_gram210_run0 : Option (Grid 12) := box30328_10_gram210_run0Rows.map Grid.ofRows
private theorem box30328_10_gram210_run0_eq : (box30328_10_gram206_right.bind (run row30328Orientation.signs 4 0x72a065b7a0b5ba75)) = box30328_10_gram210_run0 := by decide +kernel

private theorem box30328_10_gram210_run : box30328_10_gram206_right.bind (run row30328Orientation.signs 4 0x72a065b7a0b5ba75) = box30328_10_gram210_run0 :=
  box30328_10_gram210_run0_eq

private def box30328_10_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram210_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram210_left : Option (Grid 12) := box30328_10_gram210_leftRows.map Grid.ofRows
private theorem box30328_10_gram210_left_eq : splitChild? row30328Orientation.signs box30328_10_gram210_run0 0 0 0 5 (170787988178713) false = box30328_10_gram210_left := by decide +kernel

private def box30328_10_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram210_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram210_right : Option (Grid 12) := box30328_10_gram210_rightRows.map Grid.ofRows
private theorem box30328_10_gram210_right_eq : splitChild? row30328Orientation.signs box30328_10_gram210_run0 0 0 0 5 (170787988178713) true = box30328_10_gram210_right := by decide +kernel

private def box30328_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram210_left.bind (run row30328Orientation.signs 15 0xb0a7a075b052b271a051a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_10_gram211_run0 : Option (Grid 12) := box30328_10_gram211_run0Rows.map Grid.ofRows
private theorem box30328_10_gram211_run0_eq : (box30328_10_gram210_left.bind (run row30328Orientation.signs 15 0xb0a7a075b052b271a051a12071207210a0b772b571a5a152b052b2512150)) = box30328_10_gram211_run0 := by decide +kernel

private theorem box30328_10_gram211_run : box30328_10_gram210_left.bind (run row30328Orientation.signs 15 0xb0a7a075b052b271a051a12071207210a0b772b571a5a152b052b2512150) = box30328_10_gram211_run0 :=
  box30328_10_gram211_run0_eq

def box30328_10_gram211 : Tree 12 := .close 15 0xb0a7a075b052b271a051a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_10_gram211_checked : box30328_10_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram211_run (by decide +kernel)

private def box30328_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram210_right.bind (run row30328Orientation.signs 32 0x8752873282a072a032a0a8b782b6a2b58675b27580736572a372a072a0513270721072b571a5a17587656572a172b27165207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_10_gram212_run0 : Option (Grid 12) := box30328_10_gram212_run0Rows.map Grid.ofRows
private theorem box30328_10_gram212_run0_eq : (box30328_10_gram210_right.bind (run row30328Orientation.signs 32 0x8752873282a072a032a0a8b782b6a2b58675b27580736572a372a072a0513270721072b571a5a17587656572a172b27165207120721072b571a5a1526052b2512150)) = box30328_10_gram212_run0 := by decide +kernel

private def box30328_10_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram212_run0.bind (run row30328Orientation.signs 1 0x8752))).map Grid.toRows)
private def box30328_10_gram212_run32 : Option (Grid 12) := box30328_10_gram212_run32Rows.map Grid.ofRows
private theorem box30328_10_gram212_run32_eq : (box30328_10_gram212_run0.bind (run row30328Orientation.signs 1 0x8752)) = box30328_10_gram212_run32 := by decide +kernel

private theorem box30328_10_gram212_run : box30328_10_gram210_right.bind (run row30328Orientation.signs 33 0x8752873282a072a032a0a8b782b6a2b58675b27580736572a372a072a0513270721072b571a5a17587656572a172b27165207120721072b571a5a1526052b2512150) = box30328_10_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8752873282a072a032a0a8b782b6a2b58675b27580736572a372a072a0513270721072b571a5a17587656572a172b27165207120721072b571a5a1526052b2512150 box30328_10_gram212_run0_eq (box30328_10_gram212_run32_eq)

def box30328_10_gram212 : Tree 12 := .close 33 0x8752873282a072a032a0a8b782b6a2b58675b27580736572a372a072a0513270721072b571a5a17587656572a172b27165207120721072b571a5a1526052b2512150
private theorem box30328_10_gram212_checked : box30328_10_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram212_run (by decide +kernel)

def box30328_10_gram210 : Tree 12 := .split 4 0x72a065b7a0b5ba75 0 5 (170787988178713) box30328_10_gram211 box30328_10_gram212
private theorem box30328_10_gram210_checked : box30328_10_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram210_run box30328_10_gram210_left_eq box30328_10_gram210_right_eq box30328_10_gram211_checked box30328_10_gram212_checked

def box30328_10_gram206 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram207 box30328_10_gram210
private theorem box30328_10_gram206_checked : box30328_10_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram206_run box30328_10_gram206_left_eq box30328_10_gram206_right_eq box30328_10_gram207_checked box30328_10_gram210_checked

private def box30328_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram205_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_10_gram213_run0 : Option (Grid 12) := box30328_10_gram213_run0Rows.map Grid.ofRows
private theorem box30328_10_gram213_run0_eq : (box30328_10_gram205_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_10_gram213_run0 := by decide +kernel

private theorem box30328_10_gram213_run : box30328_10_gram205_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_10_gram213_run0 :=
  box30328_10_gram213_run0_eq

private def box30328_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram213_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram213_left : Option (Grid 12) := box30328_10_gram213_leftRows.map Grid.ofRows
private theorem box30328_10_gram213_left_eq : splitChild? row30328Orientation.signs box30328_10_gram213_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram213_left := by decide +kernel

private def box30328_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram213_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram213_right : Option (Grid 12) := box30328_10_gram213_rightRows.map Grid.ofRows
private theorem box30328_10_gram213_right_eq : splitChild? row30328Orientation.signs box30328_10_gram213_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram213_right := by decide +kernel

private def box30328_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram213_left.bind (run row30328Orientation.signs 13 0x6372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram214_run0 : Option (Grid 12) := box30328_10_gram214_run0Rows.map Grid.ofRows
private theorem box30328_10_gram214_run0_eq : (box30328_10_gram213_left.bind (run row30328Orientation.signs 13 0x6372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_10_gram214_run0 := by decide +kernel

private theorem box30328_10_gram214_run : box30328_10_gram213_left.bind (run row30328Orientation.signs 13 0x6372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_10_gram214_run0 :=
  box30328_10_gram214_run0_eq

private def box30328_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram214_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram214_left : Option (Grid 12) := box30328_10_gram214_leftRows.map Grid.ofRows
private theorem box30328_10_gram214_left_eq : splitChild? row30328Orientation.signs box30328_10_gram214_run0 0 0 0 5 (170787988178713) false = box30328_10_gram214_left := by decide +kernel

private def box30328_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram214_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram214_right : Option (Grid 12) := box30328_10_gram214_rightRows.map Grid.ofRows
private theorem box30328_10_gram214_right_eq : splitChild? row30328Orientation.signs box30328_10_gram214_run0 0 0 0 5 (170787988178713) true = box30328_10_gram214_right := by decide +kernel

private def box30328_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram214_left.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805263b882b6825372a08670827380738753531032103170b31031726072b271a051a1b071b072a032707120721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b02150))).map Grid.toRows)
private def box30328_10_gram215_run0 : Option (Grid 12) := box30328_10_gram215_run0Rows.map Grid.ofRows
private theorem box30328_10_gram215_run0_eq : (box30328_10_gram214_left.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805263b882b6825372a08670827380738753531032103170b31031726072b271a051a1b071b072a032707120721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b02150)) = box30328_10_gram215_run0 := by decide +kernel

private def box30328_10_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram215_run0.bind (run row30328Orientation.signs 9 0x852082b68673807363728762805263b882b6))).map Grid.toRows)
private def box30328_10_gram215_run32 : Option (Grid 12) := box30328_10_gram215_run32Rows.map Grid.ofRows
private theorem box30328_10_gram215_run32_eq : (box30328_10_gram215_run0.bind (run row30328Orientation.signs 9 0x852082b68673807363728762805263b882b6)) = box30328_10_gram215_run32 := by decide +kernel

private theorem box30328_10_gram215_run : box30328_10_gram214_left.bind (run row30328Orientation.signs 41 0x852082b68673807363728762805263b882b6825372a08670827380738753531032103170b31031726072b271a051a1b071b072a032707120721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b02150) = box30328_10_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x852082b68673807363728762805263b882b6825372a08670827380738753531032103170b31031726072b271a051a1b071b072a032707120721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b02150 box30328_10_gram215_run0_eq (box30328_10_gram215_run32_eq)

def box30328_10_gram215 : Tree 12 := .close 41 0x852082b68673807363728762805263b882b6825372a08670827380738753531032103170b31031726072b271a051a1b071b072a032707120721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b02150
private theorem box30328_10_gram215_checked : box30328_10_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram215_run (by decide +kernel)

private def box30328_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram214_right.bind (run row30328Orientation.signs 32 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130a2b5a0b5a3723172b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a0327072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_10_gram216_run0 : Option (Grid 12) := box30328_10_gram216_run0Rows.map Grid.ofRows
private theorem box30328_10_gram216_run0_eq : (box30328_10_gram214_right.bind (run row30328Orientation.signs 32 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130a2b5a0b5a3723172b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a0327072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150)) = box30328_10_gram216_run0 := by decide +kernel

private def box30328_10_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram216_run0.bind (run row30328Orientation.signs 28 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130))).map Grid.toRows)
private def box30328_10_gram216_run32 : Option (Grid 12) := box30328_10_gram216_run32Rows.map Grid.ofRows
private theorem box30328_10_gram216_run32_eq : (box30328_10_gram216_run0.bind (run row30328Orientation.signs 28 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130)) = box30328_10_gram216_run32 := by decide +kernel

private theorem box30328_10_gram216_run : box30328_10_gram214_right.bind (run row30328Orientation.signs 60 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130a2b5a0b5a3723172b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a0327072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150) = box30328_10_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130a2b5a0b5a3723172b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a0327072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150 box30328_10_gram216_run0_eq (box30328_10_gram216_run32_eq)

def box30328_10_gram216 : Tree 12 := .close 60 0x52808250852082b680738653876280526532652063b882b6825386706370827380738753b31053103210317071303172607272a032a07130a2b5a0b5a3723172b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a0327072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150
private theorem box30328_10_gram216_checked : box30328_10_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram216_run (by decide +kernel)

def box30328_10_gram214 : Tree 12 := .split 13 0x6372b052b2a0327072b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (170787988178713) box30328_10_gram215 box30328_10_gram216
private theorem box30328_10_gram214_checked : box30328_10_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram214_run box30328_10_gram214_left_eq box30328_10_gram214_right_eq box30328_10_gram215_checked box30328_10_gram216_checked

private def box30328_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram213_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75))).map Grid.toRows)
private def box30328_10_gram217_run0 : Option (Grid 12) := box30328_10_gram217_run0Rows.map Grid.ofRows
private theorem box30328_10_gram217_run0_eq : (box30328_10_gram213_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75)) = box30328_10_gram217_run0 := by decide +kernel

private theorem box30328_10_gram217_run : box30328_10_gram213_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75) = box30328_10_gram217_run0 :=
  box30328_10_gram217_run0_eq

private def box30328_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram217_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram217_left : Option (Grid 12) := box30328_10_gram217_leftRows.map Grid.ofRows
private theorem box30328_10_gram217_left_eq : splitChild? row30328Orientation.signs box30328_10_gram217_run0 0 0 0 5 (170787988178713) false = box30328_10_gram217_left := by decide +kernel

private def box30328_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram217_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram217_right : Option (Grid 12) := box30328_10_gram217_rightRows.map Grid.ofRows
private theorem box30328_10_gram217_right_eq : splitChild? row30328Orientation.signs box30328_10_gram217_run0 0 0 0 5 (170787988178713) true = box30328_10_gram217_right := by decide +kernel

private def box30328_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram217_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_10_gram218_run0 : Option (Grid 12) := box30328_10_gram218_run0Rows.map Grid.ofRows
private theorem box30328_10_gram218_run0_eq : (box30328_10_gram217_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150)) = box30328_10_gram218_run0 := by decide +kernel

private theorem box30328_10_gram218_run : box30328_10_gram217_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150) = box30328_10_gram218_run0 :=
  box30328_10_gram218_run0_eq

private def box30328_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram218_run0 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram218_left : Option (Grid 12) := box30328_10_gram218_leftRows.map Grid.ofRows
private theorem box30328_10_gram218_left_eq : splitChild? row30328Orientation.signs box30328_10_gram218_run0 0 0 0 7 (100724403282854) false = box30328_10_gram218_left := by decide +kernel

private def box30328_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram218_run0 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram218_right : Option (Grid 12) := box30328_10_gram218_rightRows.map Grid.ofRows
private theorem box30328_10_gram218_right_eq : splitChild? row30328Orientation.signs box30328_10_gram218_run0 0 0 0 7 (100724403282854) true = box30328_10_gram218_right := by decide +kernel

private def box30328_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram218_left.bind (run row30328Orientation.signs 32 0x87535382857253728752873282a072a032a0a3705310a8b7a0b782b6a2b572b58675b275876565723172b052b271a051a12071207210a0b772b571a5a172b052b271327071207210))).map Grid.toRows)
private def box30328_10_gram219_run0 : Option (Grid 12) := box30328_10_gram219_run0Rows.map Grid.ofRows
private theorem box30328_10_gram219_run0_eq : (box30328_10_gram218_left.bind (run row30328Orientation.signs 32 0x87535382857253728752873282a072a032a0a3705310a8b7a0b782b6a2b572b58675b275876565723172b052b271a051a12071207210a0b772b571a5a172b052b271327071207210)) = box30328_10_gram219_run0 := by decide +kernel

private def box30328_10_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram219_run0.bind (run row30328Orientation.signs 4 0x8753538285725372))).map Grid.toRows)
private def box30328_10_gram219_run32 : Option (Grid 12) := box30328_10_gram219_run32Rows.map Grid.ofRows
private theorem box30328_10_gram219_run32_eq : (box30328_10_gram219_run0.bind (run row30328Orientation.signs 4 0x8753538285725372)) = box30328_10_gram219_run32 := by decide +kernel

private theorem box30328_10_gram219_run : box30328_10_gram218_left.bind (run row30328Orientation.signs 36 0x87535382857253728752873282a072a032a0a3705310a8b7a0b782b6a2b572b58675b275876565723172b052b271a051a12071207210a0b772b571a5a172b052b271327071207210) = box30328_10_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x87535382857253728752873282a072a032a0a3705310a8b7a0b782b6a2b572b58675b275876565723172b052b271a051a12071207210a0b772b571a5a172b052b271327071207210 box30328_10_gram219_run0_eq (box30328_10_gram219_run32_eq)

def box30328_10_gram219 : Tree 12 := .close 36 0x87535382857253728752873282a072a032a0a3705310a8b7a0b782b6a2b572b58675b275876565723172b052b271a051a12071207210a0b772b571a5a172b052b271327071207210
private theorem box30328_10_gram219_checked : box30328_10_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram219_run (by decide +kernel)

private def box30328_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram218_right.bind (run row30328Orientation.signs 32 0x6583653263705310321063b8b3a586756572a372607232703170652053107210a2b572b571a5b275a17231726072b2713270712072b571a5a17272a07120b210b0a7a0b5a073637232707230))).map Grid.toRows)
private def box30328_10_gram220_run0 : Option (Grid 12) := box30328_10_gram220_run0Rows.map Grid.ofRows
private theorem box30328_10_gram220_run0_eq : (box30328_10_gram218_right.bind (run row30328Orientation.signs 32 0x6583653263705310321063b8b3a586756572a372607232703170652053107210a2b572b571a5b275a17231726072b2713270712072b571a5a17272a07120b210b0a7a0b5a073637232707230)) = box30328_10_gram220_run0 := by decide +kernel

private def box30328_10_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram220_run0.bind (run row30328Orientation.signs 6 0x6583653263705310321063b8))).map Grid.toRows)
private def box30328_10_gram220_run32 : Option (Grid 12) := box30328_10_gram220_run32Rows.map Grid.ofRows
private theorem box30328_10_gram220_run32_eq : (box30328_10_gram220_run0.bind (run row30328Orientation.signs 6 0x6583653263705310321063b8)) = box30328_10_gram220_run32 := by decide +kernel

private theorem box30328_10_gram220_run : box30328_10_gram218_right.bind (run row30328Orientation.signs 38 0x6583653263705310321063b8b3a586756572a372607232703170652053107210a2b572b571a5b275a17231726072b2713270712072b571a5a17272a07120b210b0a7a0b5a073637232707230) = box30328_10_gram220_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6583653263705310321063b8b3a586756572a372607232703170652053107210a2b572b571a5b275a17231726072b2713270712072b571a5a17272a07120b210b0a7a0b5a073637232707230 box30328_10_gram220_run0_eq (box30328_10_gram220_run32_eq)

def box30328_10_gram220 : Tree 12 := .close 38 0x6583653263705310321063b8b3a586756572a372607232703170652053107210a2b572b571a5b275a17231726072b2713270712072b571a5a17272a07120b210b0a7a0b5a073637232707230
private theorem box30328_10_gram220_checked : box30328_10_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram220_run (by decide +kernel)

def box30328_10_gram218 : Tree 12 := .split 6 0x72b571a5a152b052b2512150 0 7 (100724403282854) box30328_10_gram219 box30328_10_gram220
private theorem box30328_10_gram218_checked : box30328_10_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram218_run box30328_10_gram218_left_eq box30328_10_gram218_right_eq box30328_10_gram219_checked box30328_10_gram220_checked

private def box30328_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram217_right.bind (run row30328Orientation.signs 22 0x72b571a5a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_10_gram221_run0 : Option (Grid 12) := box30328_10_gram221_run0Rows.map Grid.ofRows
private theorem box30328_10_gram221_run0_eq : (box30328_10_gram217_right.bind (run row30328Orientation.signs 22 0x72b571a5a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2512150)) = box30328_10_gram221_run0 := by decide +kernel

private theorem box30328_10_gram221_run : box30328_10_gram217_right.bind (run row30328Orientation.signs 22 0x72b571a5a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2512150) = box30328_10_gram221_run0 :=
  box30328_10_gram221_run0_eq

private def box30328_10_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram221_run0 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram221_left : Option (Grid 12) := box30328_10_gram221_leftRows.map Grid.ofRows
private theorem box30328_10_gram221_left_eq : splitChild? row30328Orientation.signs box30328_10_gram221_run0 0 0 0 7 (100724403282854) false = box30328_10_gram221_left := by decide +kernel

private def box30328_10_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram221_run0 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram221_right : Option (Grid 12) := box30328_10_gram221_rightRows.map Grid.ofRows
private theorem box30328_10_gram221_right_eq : splitChild? row30328Orientation.signs box30328_10_gram221_run0 0 0 0 7 (100724403282854) true = box30328_10_gram221_right := by decide +kernel

private def box30328_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram221_left.bind (run row30328Orientation.signs 32 0x65838673873265326370873082305310321063b882b680b68675876565726072317065207120b310721072b5b1a571a5a17231726072b052b271b07172a0327071207210))).map Grid.toRows)
private def box30328_10_gram222_run0 : Option (Grid 12) := box30328_10_gram222_run0Rows.map Grid.ofRows
private theorem box30328_10_gram222_run0_eq : (box30328_10_gram221_left.bind (run row30328Orientation.signs 32 0x65838673873265326370873082305310321063b882b680b68675876565726072317065207120b310721072b5b1a571a5a17231726072b052b271b07172a0327071207210)) = box30328_10_gram222_run0 := by decide +kernel

private def box30328_10_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram222_run0.bind (run row30328Orientation.signs 2 0x65838673))).map Grid.toRows)
private def box30328_10_gram222_run32 : Option (Grid 12) := box30328_10_gram222_run32Rows.map Grid.ofRows
private theorem box30328_10_gram222_run32_eq : (box30328_10_gram222_run0.bind (run row30328Orientation.signs 2 0x65838673)) = box30328_10_gram222_run32 := by decide +kernel

private theorem box30328_10_gram222_run : box30328_10_gram221_left.bind (run row30328Orientation.signs 34 0x65838673873265326370873082305310321063b882b680b68675876565726072317065207120b310721072b5b1a571a5a17231726072b052b271b07172a0327071207210) = box30328_10_gram222_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65838673873265326370873082305310321063b882b680b68675876565726072317065207120b310721072b5b1a571a5a17231726072b052b271b07172a0327071207210 box30328_10_gram222_run0_eq (box30328_10_gram222_run32_eq)

def box30328_10_gram222 : Tree 12 := .close 34 0x65838673873265326370873082305310321063b882b680b68675876565726072317065207120b310721072b5b1a571a5a17231726072b052b271b07172a0327071207210
private theorem box30328_10_gram222_checked : box30328_10_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram222_run (by decide +kernel)

private def box30328_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram221_right.bind (run row30328Orientation.signs 32 0x85635382853265326370825082305310321063b882b6867380736072637031707130b31063b8b37672b5b1a571a5867587656572a17231726072b052b27172a032a0a3706370713065203120a07360723270))).map Grid.toRows)
private def box30328_10_gram223_run0 : Option (Grid 12) := box30328_10_gram223_run0Rows.map Grid.ofRows
private theorem box30328_10_gram223_run0_eq : (box30328_10_gram221_right.bind (run row30328Orientation.signs 32 0x85635382853265326370825082305310321063b882b6867380736072637031707130b31063b8b37672b5b1a571a5867587656572a17231726072b052b27172a032a0a3706370713065203120a07360723270)) = box30328_10_gram223_run0 := by decide +kernel

private def box30328_10_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram223_run0.bind (run row30328Orientation.signs 9 0x856353828532653263708250823053103210))).map Grid.toRows)
private def box30328_10_gram223_run32 : Option (Grid 12) := box30328_10_gram223_run32Rows.map Grid.ofRows
private theorem box30328_10_gram223_run32_eq : (box30328_10_gram223_run0.bind (run row30328Orientation.signs 9 0x856353828532653263708250823053103210)) = box30328_10_gram223_run32 := by decide +kernel

private theorem box30328_10_gram223_run : box30328_10_gram221_right.bind (run row30328Orientation.signs 41 0x85635382853265326370825082305310321063b882b6867380736072637031707130b31063b8b37672b5b1a571a5867587656572a17231726072b052b27172a032a0a3706370713065203120a07360723270) = box30328_10_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x85635382853265326370825082305310321063b882b6867380736072637031707130b31063b8b37672b5b1a571a5867587656572a17231726072b052b27172a032a0a3706370713065203120a07360723270 box30328_10_gram223_run0_eq (box30328_10_gram223_run32_eq)

def box30328_10_gram223 : Tree 12 := .close 41 0x85635382853265326370825082305310321063b882b6867380736072637031707130b31063b8b37672b5b1a571a5867587656572a17231726072b052b27172a032a0a3706370713065203120a07360723270
private theorem box30328_10_gram223_checked : box30328_10_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram223_run (by decide +kernel)

def box30328_10_gram221 : Tree 12 := .split 22 0x72b571a5a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b052b2512150 0 7 (100724403282854) box30328_10_gram222 box30328_10_gram223
private theorem box30328_10_gram221_checked : box30328_10_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram217_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram221_run box30328_10_gram221_left_eq box30328_10_gram221_right_eq box30328_10_gram222_checked box30328_10_gram223_checked

def box30328_10_gram217 : Tree 12 := .split 6 0x807372a0b3a787b5a0b5ba75 0 5 (170787988178713) box30328_10_gram218 box30328_10_gram221
private theorem box30328_10_gram217_checked : box30328_10_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram217_run box30328_10_gram217_left_eq box30328_10_gram217_right_eq box30328_10_gram218_checked box30328_10_gram221_checked

def box30328_10_gram213 : Tree 12 := .split 1 0xa073 5 7 (-139057128377980) box30328_10_gram214 box30328_10_gram217
private theorem box30328_10_gram213_checked : box30328_10_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram213_run box30328_10_gram213_left_eq box30328_10_gram213_right_eq box30328_10_gram214_checked box30328_10_gram217_checked

def box30328_10_gram205 : Tree 12 := .split 0 0x0 0 7 (89047139133544) box30328_10_gram206 box30328_10_gram213
theorem box30328_10_gram205_checked : box30328_10_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram205_run box30328_10_gram205_left_eq box30328_10_gram205_right_eq box30328_10_gram206_checked box30328_10_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

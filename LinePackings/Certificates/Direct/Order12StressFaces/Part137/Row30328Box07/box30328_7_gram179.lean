module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram178_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_7_gram179_run0 : Option (Grid 12) := box30328_7_gram179_run0Rows.map Grid.ofRows
private theorem box30328_7_gram179_run0_eq : (box30328_7_gram178_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_7_gram179_run0 := by decide +kernel

private theorem box30328_7_gram179_run : box30328_7_gram178_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_7_gram179_run0 :=
  box30328_7_gram179_run0_eq

private def box30328_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram179_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram179_left : Option (Grid 12) := box30328_7_gram179_leftRows.map Grid.ofRows
private theorem box30328_7_gram179_left_eq : splitChild? row30328Orientation.signs box30328_7_gram179_run0 0 0 0 7 (87828585099816) false = box30328_7_gram179_left := by decide +kernel

private def box30328_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram179_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram179_right : Option (Grid 12) := box30328_7_gram179_rightRows.map Grid.ofRows
private theorem box30328_7_gram179_right_eq : splitChild? row30328Orientation.signs box30328_7_gram179_run0 0 0 0 7 (87828585099816) true = box30328_7_gram179_right := by decide +kernel

private theorem box30328_7_gram180_run : box30328_7_gram179_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram179_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram179_left

private def box30328_7_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram179_left 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram180_left : Option (Grid 12) := box30328_7_gram180_leftRows.map Grid.ofRows
private theorem box30328_7_gram180_left_eq : splitChild? row30328Orientation.signs box30328_7_gram179_left 0 0 5 7 (-137600055727039) false = box30328_7_gram180_left := by decide +kernel

private def box30328_7_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram179_left 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram180_right : Option (Grid 12) := box30328_7_gram180_rightRows.map Grid.ofRows
private theorem box30328_7_gram180_right_eq : splitChild? row30328Orientation.signs box30328_7_gram179_left 0 0 5 7 (-137600055727039) true = box30328_7_gram180_right := by decide +kernel

private def box30328_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram180_left.bind (run row30328Orientation.signs 32 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072721071a5b0a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram181_run0 : Option (Grid 12) := box30328_7_gram181_run0Rows.map Grid.ofRows
private theorem box30328_7_gram181_run0_eq : (box30328_7_gram180_left.bind (run row30328Orientation.signs 32 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072721071a5b0a5b052a051712072b5a1b5b2a5ba75)) = box30328_7_gram181_run0 := by decide +kernel

private def box30328_7_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram181_run0.bind (run row30328Orientation.signs 32 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b0))).map Grid.toRows)
private def box30328_7_gram181_run32 : Option (Grid 12) := box30328_7_gram181_run32Rows.map Grid.ofRows
private theorem box30328_7_gram181_run32_eq : (box30328_7_gram181_run0.bind (run row30328Orientation.signs 32 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b0)) = box30328_7_gram181_run32 := by decide +kernel

private def box30328_7_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram181_run32.bind (run row30328Orientation.signs 8 0x72b571a5a072b271a051a1b072a07120))).map Grid.toRows)
private def box30328_7_gram181_run64 : Option (Grid 12) := box30328_7_gram181_run64Rows.map Grid.ofRows
private theorem box30328_7_gram181_run64_eq : (box30328_7_gram181_run32.bind (run row30328Orientation.signs 8 0x72b571a5a072b271a051a1b072a07120)) = box30328_7_gram181_run64 := by decide +kernel

private theorem box30328_7_gram181_run : box30328_7_gram180_left.bind (run row30328Orientation.signs 72 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072721071a5b0a5b052a051712072b5a1b5b2a5ba75) = box30328_7_gram181_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072721071a5b0a5b052a051712072b5a1b5b2a5ba75 box30328_7_gram181_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b0 box30328_7_gram181_run32_eq (box30328_7_gram181_run64_eq))

private def box30328_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram181_run64 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram181_left : Option (Grid 12) := box30328_7_gram181_leftRows.map Grid.ofRows
private theorem box30328_7_gram181_left_eq : splitChild? row30328Orientation.signs box30328_7_gram181_run64 0 0 0 5 (170034514266316) false = box30328_7_gram181_left := by decide +kernel

private def box30328_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram181_run64 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram181_right : Option (Grid 12) := box30328_7_gram181_rightRows.map Grid.ofRows
private theorem box30328_7_gram181_right_eq : splitChild? row30328Orientation.signs box30328_7_gram181_run64 0 0 0 5 (170034514266316) true = box30328_7_gram181_right := by decide +kernel

private def box30328_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram181_left.bind (run row30328Orientation.signs 32 0x6583867365726372537272a032a0a270531063b872b586758765b3a26572a3723172a072a051a1b03270b2107210a0b772b571a5a172b052b271b07172a021507120))).map Grid.toRows)
private def box30328_7_gram182_run0 : Option (Grid 12) := box30328_7_gram182_run0Rows.map Grid.ofRows
private theorem box30328_7_gram182_run0_eq : (box30328_7_gram181_left.bind (run row30328Orientation.signs 32 0x6583867365726372537272a032a0a270531063b872b586758765b3a26572a3723172a072a051a1b03270b2107210a0b772b571a5a172b052b271b07172a021507120)) = box30328_7_gram182_run0 := by decide +kernel

private def box30328_7_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram182_run0.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_7_gram182_run32 : Option (Grid 12) := box30328_7_gram182_run32Rows.map Grid.ofRows
private theorem box30328_7_gram182_run32_eq : (box30328_7_gram182_run0.bind (run row30328Orientation.signs 1 0x6583)) = box30328_7_gram182_run32 := by decide +kernel

private theorem box30328_7_gram182_run : box30328_7_gram181_left.bind (run row30328Orientation.signs 33 0x6583867365726372537272a032a0a270531063b872b586758765b3a26572a3723172a072a051a1b03270b2107210a0b772b571a5a172b052b271b07172a021507120) = box30328_7_gram182_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x6583867365726372537272a032a0a270531063b872b586758765b3a26572a3723172a072a051a1b03270b2107210a0b772b571a5a172b052b271b07172a021507120 box30328_7_gram182_run0_eq (box30328_7_gram182_run32_eq)

def box30328_7_gram182 : Tree 12 := .close 33 0x6583867365726372537272a032a0a270531063b872b586758765b3a26572a3723172a072a051a1b03270b2107210a0b772b571a5a172b052b271b07172a021507120
private theorem box30328_7_gram182_checked : box30328_7_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram181_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram182_run (by decide +kernel)

private def box30328_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram181_right.bind (run row30328Orientation.signs 32 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5b1a571a586758765b3a26572a372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a56372a172a0726072b052b27172a0327021507120))).map Grid.toRows)
private def box30328_7_gram183_run0 : Option (Grid 12) := box30328_7_gram183_run0Rows.map Grid.ofRows
private theorem box30328_7_gram183_run0_eq : (box30328_7_gram181_right.bind (run row30328Orientation.signs 32 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5b1a571a586758765b3a26572a372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a56372a172a0726072b052b27172a0327021507120)) = box30328_7_gram183_run0 := by decide +kernel

private def box30328_7_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram183_run0.bind (run row30328Orientation.signs 32 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5))).map Grid.toRows)
private def box30328_7_gram183_run32 : Option (Grid 12) := box30328_7_gram183_run32Rows.map Grid.ofRows
private theorem box30328_7_gram183_run32_eq : (box30328_7_gram183_run0.bind (run row30328Orientation.signs 32 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5)) = box30328_7_gram183_run32 := by decide +kernel

private def box30328_7_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram183_run32.bind (run row30328Orientation.signs 5 0x86535382637285326532))).map Grid.toRows)
private def box30328_7_gram183_run64 : Option (Grid 12) := box30328_7_gram183_run64Rows.map Grid.ofRows
private theorem box30328_7_gram183_run64_eq : (box30328_7_gram183_run32.bind (run row30328Orientation.signs 5 0x86535382637285326532)) = box30328_7_gram183_run64 := by decide +kernel

private theorem box30328_7_gram183_run : box30328_7_gram181_right.bind (run row30328Orientation.signs 69 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5b1a571a586758765b3a26572a372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a56372a172a0726072b052b27172a0327021507120) = box30328_7_gram183_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5b1a571a586758765b3a26572a372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a56372a172a0726072b052b27172a0327021507120 box30328_7_gram183_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5 box30328_7_gram183_run32_eq (box30328_7_gram183_run64_eq))

def box30328_7_gram183 : Tree 12 := .close 69 0x8653538263728532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a372a172a0726072b052b271a051a1b071b072a032a0b37063703170b310531063b8a8b7a2b572b5b1a571a586758765b3a26572a372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a56372a172a0726072b052b27172a0327021507120
private theorem box30328_7_gram183_checked : box30328_7_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram183_run (by decide +kernel)

def box30328_7_gram181 : Tree 12 := .split 72 0x72b571a5a072b271a051a1b072a0712072b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072721071a5b0a5b052a051712072b5a1b5b2a5ba75 0 5 (170034514266316) box30328_7_gram182 box30328_7_gram183
private theorem box30328_7_gram181_checked : box30328_7_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram181_run box30328_7_gram181_left_eq box30328_7_gram181_right_eq box30328_7_gram182_checked box30328_7_gram183_checked

private def box30328_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram180_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_7_gram184_run0 : Option (Grid 12) := box30328_7_gram184_run0Rows.map Grid.ofRows
private theorem box30328_7_gram184_run0_eq : (box30328_7_gram180_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_7_gram184_run0 := by decide +kernel

private theorem box30328_7_gram184_run : box30328_7_gram180_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_7_gram184_run0 :=
  box30328_7_gram184_run0_eq

private def box30328_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram184_run0 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram184_left : Option (Grid 12) := box30328_7_gram184_leftRows.map Grid.ofRows
private theorem box30328_7_gram184_left_eq : splitChild? row30328Orientation.signs box30328_7_gram184_run0 0 0 0 5 (170034514266316) false = box30328_7_gram184_left := by decide +kernel

private def box30328_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram184_run0 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram184_right : Option (Grid 12) := box30328_7_gram184_rightRows.map Grid.ofRows
private theorem box30328_7_gram184_right_eq : splitChild? row30328Orientation.signs box30328_7_gram184_run0 0 0 0 5 (170034514266316) true = box30328_7_gram184_right := by decide +kernel

private def box30328_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram184_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5a075b271a051a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_7_gram185_run0 : Option (Grid 12) := box30328_7_gram185_run0Rows.map Grid.ofRows
private theorem box30328_7_gram185_run0_eq : (box30328_7_gram184_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5a075b271a051a12071207210a0b772b571a5a152b052b2512150)) = box30328_7_gram185_run0 := by decide +kernel

private theorem box30328_7_gram185_run : box30328_7_gram184_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5a075b271a051a12071207210a0b772b571a5a152b052b2512150) = box30328_7_gram185_run0 :=
  box30328_7_gram185_run0_eq

def box30328_7_gram185 : Tree 12 := .close 16 0x20a7a2b572b5a075b271a051a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_7_gram185_checked : box30328_7_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram185_run (by decide +kernel)

private def box30328_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram184_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram186_run0 : Option (Grid 12) := box30328_7_gram186_run0Rows.map Grid.ofRows
private theorem box30328_7_gram186_run0_eq : (box30328_7_gram184_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_7_gram186_run0 := by decide +kernel

private theorem box30328_7_gram186_run : box30328_7_gram184_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150) = box30328_7_gram186_run0 :=
  box30328_7_gram186_run0_eq

def box30328_7_gram186 : Tree 12 := .close 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_7_gram186_checked : box30328_7_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram186_run (by decide +kernel)

def box30328_7_gram184 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (170034514266316) box30328_7_gram185 box30328_7_gram186
private theorem box30328_7_gram184_checked : box30328_7_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram184_run box30328_7_gram184_left_eq box30328_7_gram184_right_eq box30328_7_gram185_checked box30328_7_gram186_checked

def box30328_7_gram180 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram181 box30328_7_gram184
private theorem box30328_7_gram180_checked : box30328_7_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram180_run box30328_7_gram180_left_eq box30328_7_gram180_right_eq box30328_7_gram181_checked box30328_7_gram184_checked

private def box30328_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram179_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_7_gram187_run0 : Option (Grid 12) := box30328_7_gram187_run0Rows.map Grid.ofRows
private theorem box30328_7_gram187_run0_eq : (box30328_7_gram179_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_7_gram187_run0 := by decide +kernel

private theorem box30328_7_gram187_run : box30328_7_gram179_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_7_gram187_run0 :=
  box30328_7_gram187_run0_eq

private def box30328_7_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram187_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram187_left : Option (Grid 12) := box30328_7_gram187_leftRows.map Grid.ofRows
private theorem box30328_7_gram187_left_eq : splitChild? row30328Orientation.signs box30328_7_gram187_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram187_left := by decide +kernel

private def box30328_7_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram187_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram187_right : Option (Grid 12) := box30328_7_gram187_rightRows.map Grid.ofRows
private theorem box30328_7_gram187_right_eq : splitChild? row30328Orientation.signs box30328_7_gram187_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram187_right := by decide +kernel

private def box30328_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram187_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram188_run0 : Option (Grid 12) := box30328_7_gram188_run0Rows.map Grid.ofRows
private theorem box30328_7_gram188_run0_eq : (box30328_7_gram187_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_7_gram188_run0 := by decide +kernel

private theorem box30328_7_gram188_run : box30328_7_gram187_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_7_gram188_run0 :=
  box30328_7_gram188_run0_eq

private def box30328_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram188_run0 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram188_left : Option (Grid 12) := box30328_7_gram188_leftRows.map Grid.ofRows
private theorem box30328_7_gram188_left_eq : splitChild? row30328Orientation.signs box30328_7_gram188_run0 0 0 0 5 (170034514266316) false = box30328_7_gram188_left := by decide +kernel

private def box30328_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram188_run0 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram188_right : Option (Grid 12) := box30328_7_gram188_rightRows.map Grid.ofRows
private theorem box30328_7_gram188_right_eq : splitChild? row30328Orientation.signs box30328_7_gram188_run0 0 0 0 5 (170034514266316) true = box30328_7_gram188_right := by decide +kernel

private def box30328_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram188_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051a1b071b0b3a072a032a03170a37261723172a0726072b052b271b071a051a1b072a032707120721072b571a5b0a5a051a1b0b2a0a0b5b0a5b052a051a1b02150))).map Grid.toRows)
private def box30328_7_gram189_run0 : Option (Grid 12) := box30328_7_gram189_run0Rows.map Grid.ofRows
private theorem box30328_7_gram189_run0_eq : (box30328_7_gram188_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051a1b071b0b3a072a032a03170a37261723172a0726072b052b271b071a051a1b072a032707120721072b571a5b0a5a051a1b0b2a0a0b5b0a5b052a051a1b02150)) = box30328_7_gram189_run0 := by decide +kernel

private def box30328_7_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram189_run0.bind (run row30328Orientation.signs 32 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051))).map Grid.toRows)
private def box30328_7_gram189_run32 : Option (Grid 12) := box30328_7_gram189_run32Rows.map Grid.ofRows
private theorem box30328_7_gram189_run32_eq : (box30328_7_gram189_run0.bind (run row30328Orientation.signs 32 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051)) = box30328_7_gram189_run32 := by decide +kernel

private def box30328_7_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram189_run32.bind (run row30328Orientation.signs 2 0x653232a0))).map Grid.toRows)
private def box30328_7_gram189_run64 : Option (Grid 12) := box30328_7_gram189_run64Rows.map Grid.ofRows
private theorem box30328_7_gram189_run64_eq : (box30328_7_gram189_run32.bind (run row30328Orientation.signs 2 0x653232a0)) = box30328_7_gram189_run64 := by decide +kernel

private theorem box30328_7_gram189_run : box30328_7_gram188_left.bind (run row30328Orientation.signs 66 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051a1b071b0b3a072a032a03170a37261723172a0726072b052b271b071a051a1b072a032707120721072b571a5b0a5a051a1b0b2a0a0b5b0a5b052a051a1b02150) = box30328_7_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051a1b071b0b3a072a032a03170a37261723172a0726072b052b271b071a051a1b072a032707120721072b571a5b0a5a051a1b0b2a0a0b5b0a5b052a051a1b02150 box30328_7_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051 box30328_7_gram189_run32_eq (box30328_7_gram189_run64_eq))

def box30328_7_gram189 : Tree 12 := .close 66 0x653232a063b865838653a3726372653232a0867063b8867380738753a2536572a3726372a072a05172a032a0b310531063b8a2b5b1a5a372a17286b16571b271b071a051a1b071b0b3a072a032a03170a37261723172a0726072b052b271b071a051a1b072a032707120721072b571a5b0a5a051a1b0b2a0a0b5b0a5b052a051a1b02150
private theorem box30328_7_gram189_checked : box30328_7_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram189_run (by decide +kernel)

private def box30328_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram188_right.bind (run row30328Orientation.signs 32 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052a05187b0a1b0b2a031707130a0b5b1a5b0a53172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_7_gram190_run0 : Option (Grid 12) := box30328_7_gram190_run0Rows.map Grid.ofRows
private theorem box30328_7_gram190_run0_eq : (box30328_7_gram188_right.bind (run row30328Orientation.signs 32 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052a05187b0a1b0b2a031707130a0b5b1a5b0a53172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150)) = box30328_7_gram190_run0 := by decide +kernel

private def box30328_7_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram190_run0.bind (run row30328Orientation.signs 32 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052))).map Grid.toRows)
private def box30328_7_gram190_run32 : Option (Grid 12) := box30328_7_gram190_run32Rows.map Grid.ofRows
private theorem box30328_7_gram190_run32_eq : (box30328_7_gram190_run0.bind (run row30328Orientation.signs 32 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052)) = box30328_7_gram190_run32 := by decide +kernel

private def box30328_7_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram190_run32.bind (run row30328Orientation.signs 16 0x207676b572b56085b26565837083807372638653538260728762805285326532))).map Grid.toRows)
private def box30328_7_gram190_run64 : Option (Grid 12) := box30328_7_gram190_run64Rows.map Grid.ofRows
private theorem box30328_7_gram190_run64_eq : (box30328_7_gram190_run32.bind (run row30328Orientation.signs 16 0x207676b572b56085b26565837083807372638653538260728762805285326532)) = box30328_7_gram190_run64 := by decide +kernel

private theorem box30328_7_gram190_run : box30328_7_gram188_right.bind (run row30328Orientation.signs 80 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052a05187b0a1b0b2a031707130a0b5b1a5b0a53172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150) = box30328_7_gram190_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052a05187b0a1b0b2a031707130a0b5b1a5b0a53172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150 box30328_7_gram190_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052 box30328_7_gram190_run32_eq (box30328_7_gram190_run64_eq))

def box30328_7_gram190 : Tree 12 := .close 80 0x207676b572b56085b2656583708380737263865353826072876280528532653272a06370652063b882b6a2b58253607286a0b2a082a072a0b3a58073a8538753a672a3726072a051a1b072a08230b31053103210a8b7a2b5a0b5b1a5b0a5b052a05187b0a1b0b2a031707130a0b5b1a5b0a53172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150
private theorem box30328_7_gram190_checked : box30328_7_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram190_run (by decide +kernel)

def box30328_7_gram188 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (170034514266316) box30328_7_gram189 box30328_7_gram190
private theorem box30328_7_gram188_checked : box30328_7_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram188_run box30328_7_gram188_left_eq box30328_7_gram188_right_eq box30328_7_gram189_checked box30328_7_gram190_checked

private def box30328_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram187_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75))).map Grid.toRows)
private def box30328_7_gram191_run0 : Option (Grid 12) := box30328_7_gram191_run0Rows.map Grid.ofRows
private theorem box30328_7_gram191_run0_eq : (box30328_7_gram187_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75)) = box30328_7_gram191_run0 := by decide +kernel

private theorem box30328_7_gram191_run : box30328_7_gram187_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75) = box30328_7_gram191_run0 :=
  box30328_7_gram191_run0_eq

private def box30328_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram191_run0 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram191_left : Option (Grid 12) := box30328_7_gram191_leftRows.map Grid.ofRows
private theorem box30328_7_gram191_left_eq : splitChild? row30328Orientation.signs box30328_7_gram191_run0 0 0 0 5 (170034514266316) false = box30328_7_gram191_left := by decide +kernel

private def box30328_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram191_run0 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram191_right : Option (Grid 12) := box30328_7_gram191_rightRows.map Grid.ofRows
private theorem box30328_7_gram191_right_eq : splitChild? row30328Orientation.signs box30328_7_gram191_run0 0 0 0 5 (170034514266316) true = box30328_7_gram191_right := by decide +kernel

private def box30328_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram191_left.bind (run row30328Orientation.signs 8 0x652072b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_7_gram192_run0 : Option (Grid 12) := box30328_7_gram192_run0Rows.map Grid.ofRows
private theorem box30328_7_gram192_run0_eq : (box30328_7_gram191_left.bind (run row30328Orientation.signs 8 0x652072b571a5a152b0526052b2512150)) = box30328_7_gram192_run0 := by decide +kernel

private theorem box30328_7_gram192_run : box30328_7_gram191_left.bind (run row30328Orientation.signs 8 0x652072b571a5a152b0526052b2512150) = box30328_7_gram192_run0 :=
  box30328_7_gram192_run0_eq

private def box30328_7_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram192_run0 0 0 0 7 (99572289266459) false).map Grid.toRows)
private def box30328_7_gram192_left : Option (Grid 12) := box30328_7_gram192_leftRows.map Grid.ofRows
private theorem box30328_7_gram192_left_eq : splitChild? row30328Orientation.signs box30328_7_gram192_run0 0 0 0 7 (99572289266459) false = box30328_7_gram192_left := by decide +kernel

private def box30328_7_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram192_run0 0 0 0 7 (99572289266459) true).map Grid.toRows)
private def box30328_7_gram192_right : Option (Grid 12) := box30328_7_gram192_rightRows.map Grid.ofRows
private theorem box30328_7_gram192_right_eq : splitChild? row30328Orientation.signs box30328_7_gram192_run0 0 0 0 7 (99572289266459) true = box30328_7_gram192_right := by decide +kernel

private def box30328_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram192_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_7_gram193_run0 : Option (Grid 12) := box30328_7_gram193_run0Rows.map Grid.ofRows
private theorem box30328_7_gram193_run0_eq : (box30328_7_gram192_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210)) = box30328_7_gram193_run0 := by decide +kernel

private theorem box30328_7_gram193_run : box30328_7_gram192_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210) = box30328_7_gram193_run0 :=
  box30328_7_gram193_run0_eq

def box30328_7_gram193 : Tree 12 := .close 8 0x7150712072b571a5a172b27171207210
private theorem box30328_7_gram193_checked : box30328_7_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram193_run (by decide +kernel)

private def box30328_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram192_right.bind (run row30328Orientation.signs 32 0x8076768586758765807365726072873282a072a032a08730a8b7a0b782b680b6a2b572b58675b27587656572a3726072b052b271a051a1b072a032707120a0b7a2b572b5b05272a0b210b0a7a073))).map Grid.toRows)
private def box30328_7_gram194_run0 : Option (Grid 12) := box30328_7_gram194_run0Rows.map Grid.ofRows
private theorem box30328_7_gram194_run0_eq : (box30328_7_gram192_right.bind (run row30328Orientation.signs 32 0x8076768586758765807365726072873282a072a032a08730a8b7a0b782b680b6a2b572b58675b27587656572a3726072b052b271a051a1b072a032707120a0b7a2b572b5b05272a0b210b0a7a073)) = box30328_7_gram194_run0 := by decide +kernel

private def box30328_7_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram194_run0.bind (run row30328Orientation.signs 7 0x8076768586758765807365726072))).map Grid.toRows)
private def box30328_7_gram194_run32 : Option (Grid 12) := box30328_7_gram194_run32Rows.map Grid.ofRows
private theorem box30328_7_gram194_run32_eq : (box30328_7_gram194_run0.bind (run row30328Orientation.signs 7 0x8076768586758765807365726072)) = box30328_7_gram194_run32 := by decide +kernel

private theorem box30328_7_gram194_run : box30328_7_gram192_right.bind (run row30328Orientation.signs 39 0x8076768586758765807365726072873282a072a032a08730a8b7a0b782b680b6a2b572b58675b27587656572a3726072b052b271a051a1b072a032707120a0b7a2b572b5b05272a0b210b0a7a073) = box30328_7_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8076768586758765807365726072873282a072a032a08730a8b7a0b782b680b6a2b572b58675b27587656572a3726072b052b271a051a1b072a032707120a0b7a2b572b5b05272a0b210b0a7a073 box30328_7_gram194_run0_eq (box30328_7_gram194_run32_eq)

def box30328_7_gram194 : Tree 12 := .close 39 0x8076768586758765807365726072873282a072a032a08730a8b7a0b782b680b6a2b572b58675b27587656572a3726072b052b271a051a1b072a032707120a0b7a2b572b5b05272a0b210b0a7a073
private theorem box30328_7_gram194_checked : box30328_7_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram194_run (by decide +kernel)

def box30328_7_gram192 : Tree 12 := .split 8 0x652072b571a5a152b0526052b2512150 0 7 (99572289266459) box30328_7_gram193 box30328_7_gram194
private theorem box30328_7_gram192_checked : box30328_7_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram192_run box30328_7_gram192_left_eq box30328_7_gram192_right_eq box30328_7_gram193_checked box30328_7_gram194_checked

private def box30328_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram191_right.bind (run row30328Orientation.signs 16 0xb0a56372b0526052b2a03270652072b5a0b571a5b0a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_7_gram195_run0 : Option (Grid 12) := box30328_7_gram195_run0Rows.map Grid.ofRows
private theorem box30328_7_gram195_run0_eq : (box30328_7_gram191_right.bind (run row30328Orientation.signs 16 0xb0a56372b0526052b2a03270652072b5a0b571a5b0a5a152b0526052b2512150)) = box30328_7_gram195_run0 := by decide +kernel

private theorem box30328_7_gram195_run : box30328_7_gram191_right.bind (run row30328Orientation.signs 16 0xb0a56372b0526052b2a03270652072b5a0b571a5b0a5a152b0526052b2512150) = box30328_7_gram195_run0 :=
  box30328_7_gram195_run0_eq

private def box30328_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram195_run0 0 0 0 7 (99572289266459) false).map Grid.toRows)
private def box30328_7_gram195_left : Option (Grid 12) := box30328_7_gram195_leftRows.map Grid.ofRows
private theorem box30328_7_gram195_left_eq : splitChild? row30328Orientation.signs box30328_7_gram195_run0 0 0 0 7 (99572289266459) false = box30328_7_gram195_left := by decide +kernel

private def box30328_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram195_run0 0 0 0 7 (99572289266459) true).map Grid.toRows)
private def box30328_7_gram195_right : Option (Grid 12) := box30328_7_gram195_rightRows.map Grid.ofRows
private theorem box30328_7_gram195_right_eq : splitChild? row30328Orientation.signs box30328_7_gram195_run0 0 0 0 7 (99572289266459) true = box30328_7_gram195_right := by decide +kernel

private def box30328_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram195_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a05310321063b8a8b782b680b6a2b58675b27587656572a072607231707120b310721072b5b1a571a5a1723172b052b271b071327071207210))).map Grid.toRows)
private def box30328_7_gram196_run0 : Option (Grid 12) := box30328_7_gram196_run0Rows.map Grid.ofRows
private theorem box30328_7_gram196_run0_eq : (box30328_7_gram195_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a05310321063b8a8b782b680b6a2b58675b27587656572a072607231707120b310721072b5b1a571a5a1723172b052b271b071327071207210)) = box30328_7_gram196_run0 := by decide +kernel

private def box30328_7_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram196_run0.bind (run row30328Orientation.signs 2 0x76535382))).map Grid.toRows)
private def box30328_7_gram196_run32 : Option (Grid 12) := box30328_7_gram196_run32Rows.map Grid.ofRows
private theorem box30328_7_gram196_run32_eq : (box30328_7_gram196_run0.bind (run row30328Orientation.signs 2 0x76535382)) = box30328_7_gram196_run32 := by decide +kernel

private theorem box30328_7_gram196_run : box30328_7_gram195_left.bind (run row30328Orientation.signs 34 0x7653538285728732653282a05310321063b8a8b782b680b6a2b58675b27587656572a072607231707120b310721072b5b1a571a5a1723172b052b271b071327071207210) = box30328_7_gram196_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x7653538285728732653282a05310321063b8a8b782b680b6a2b58675b27587656572a072607231707120b310721072b5b1a571a5a1723172b052b271b071327071207210 box30328_7_gram196_run0_eq (box30328_7_gram196_run32_eq)

def box30328_7_gram196 : Tree 12 := .close 34 0x7653538285728732653282a05310321063b8a8b782b680b6a2b58675b27587656572a072607231707120b310721072b5b1a571a5a1723172b052b271b071327071207210
private theorem box30328_7_gram196_checked : box30328_7_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram196_run (by decide +kernel)

private def box30328_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram195_right.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a032707130312063b8b37672b5a0b571a5b0a58675a073a172b052b2a072a063703270713065203120))).map Grid.toRows)
private def box30328_7_gram197_run0 : Option (Grid 12) := box30328_7_gram197_run0Rows.map Grid.ofRows
private theorem box30328_7_gram197_run0_eq : (box30328_7_gram195_right.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a032707130312063b8b37672b5a0b571a5b0a58675a073a172b052b2a072a063703270713065203120)) = box30328_7_gram197_run0 := by decide +kernel

private def box30328_7_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram197_run0.bind (run row30328Orientation.signs 29 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a5))).map Grid.toRows)
private def box30328_7_gram197_run32 : Option (Grid 12) := box30328_7_gram197_run32Rows.map Grid.ofRows
private theorem box30328_7_gram197_run32_eq : (box30328_7_gram197_run0.bind (run row30328Orientation.signs 29 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a5)) = box30328_7_gram197_run32 := by decide +kernel

private theorem box30328_7_gram197_run : box30328_7_gram195_right.bind (run row30328Orientation.signs 61 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a032707130312063b8b37672b5a0b571a5b0a58675a073a172b052b2a072a063703270713065203120) = box30328_7_gram197_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a032707130312063b8b37672b5a0b571a5b0a58675a073a172b052b2a072a063703270713065203120 box30328_7_gram197_run0_eq (box30328_7_gram197_run32_eq)

def box30328_7_gram197 : Tree 12 := .close 61 0x876087308630763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a032707130312063b8b37672b5a0b571a5b0a58675a073a172b052b2a072a063703270713065203120
private theorem box30328_7_gram197_checked : box30328_7_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram197_run (by decide +kernel)

def box30328_7_gram195 : Tree 12 := .split 16 0xb0a56372b0526052b2a03270652072b5a0b571a5b0a5a152b0526052b2512150 0 7 (99572289266459) box30328_7_gram196 box30328_7_gram197
private theorem box30328_7_gram195_checked : box30328_7_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram195_run box30328_7_gram195_left_eq box30328_7_gram195_right_eq box30328_7_gram196_checked box30328_7_gram197_checked

def box30328_7_gram191 : Tree 12 := .split 7 0x807372a065b7b3a787b5a0b5ba75 0 5 (170034514266316) box30328_7_gram192 box30328_7_gram195
private theorem box30328_7_gram191_checked : box30328_7_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram191_run box30328_7_gram191_left_eq box30328_7_gram191_right_eq box30328_7_gram192_checked box30328_7_gram195_checked

def box30328_7_gram187 : Tree 12 := .split 1 0xa073 5 7 (-137600055727039) box30328_7_gram188 box30328_7_gram191
private theorem box30328_7_gram187_checked : box30328_7_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram187_run box30328_7_gram187_left_eq box30328_7_gram187_right_eq box30328_7_gram188_checked box30328_7_gram191_checked

def box30328_7_gram179 : Tree 12 := .split 2 0x61202150 0 7 (87828585099816) box30328_7_gram180 box30328_7_gram187
theorem box30328_7_gram179_checked : box30328_7_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram179_run box30328_7_gram179_left_eq box30328_7_gram179_right_eq box30328_7_gram180_checked box30328_7_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

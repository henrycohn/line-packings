module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram172_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_8_gram173_run0 : Option (Grid 12) := box30328_8_gram173_run0Rows.map Grid.ofRows
private theorem box30328_8_gram173_run0_eq : (box30328_8_gram172_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_8_gram173_run0 := by decide +kernel

private theorem box30328_8_gram173_run : box30328_8_gram172_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_8_gram173_run0 :=
  box30328_8_gram173_run0_eq

private def box30328_8_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram173_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram173_left : Option (Grid 12) := box30328_8_gram173_leftRows.map Grid.ofRows
private theorem box30328_8_gram173_left_eq : splitChild? row30328Orientation.signs box30328_8_gram173_run0 0 0 0 5 (182007169120735) false = box30328_8_gram173_left := by decide +kernel

private def box30328_8_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram173_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram173_right : Option (Grid 12) := box30328_8_gram173_rightRows.map Grid.ofRows
private theorem box30328_8_gram173_right_eq : splitChild? row30328Orientation.signs box30328_8_gram173_run0 0 0 0 5 (182007169120735) true = box30328_8_gram173_right := by decide +kernel

private def box30328_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram173_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_8_gram174_run0 : Option (Grid 12) := box30328_8_gram174_run0Rows.map Grid.ofRows
private theorem box30328_8_gram174_run0_eq : (box30328_8_gram173_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_8_gram174_run0 := by decide +kernel

private theorem box30328_8_gram174_run : box30328_8_gram173_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_8_gram174_run0 :=
  box30328_8_gram174_run0_eq

private def box30328_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram174_left : Option (Grid 12) := box30328_8_gram174_leftRows.map Grid.ofRows
private theorem box30328_8_gram174_left_eq : splitChild? row30328Orientation.signs box30328_8_gram174_run0 0 0 0 7 (88234466724835) false = box30328_8_gram174_left := by decide +kernel

private def box30328_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram174_right : Option (Grid 12) := box30328_8_gram174_rightRows.map Grid.ofRows
private theorem box30328_8_gram174_right_eq : splitChild? row30328Orientation.signs box30328_8_gram174_run0 0 0 0 7 (88234466724835) true = box30328_8_gram174_right := by decide +kernel

private theorem box30328_8_gram175_run : box30328_8_gram174_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram174_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram174_left

private def box30328_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_left 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram175_left : Option (Grid 12) := box30328_8_gram175_leftRows.map Grid.ofRows
private theorem box30328_8_gram175_left_eq : splitChild? row30328Orientation.signs box30328_8_gram174_left 0 0 5 7 (-182993752662158) false = box30328_8_gram175_left := by decide +kernel

private def box30328_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_left 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram175_right : Option (Grid 12) := box30328_8_gram175_rightRows.map Grid.ofRows
private theorem box30328_8_gram175_right_eq : splitChild? row30328Orientation.signs box30328_8_gram174_left 0 0 5 7 (-182993752662158) true = box30328_8_gram175_right := by decide +kernel

private def box30328_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram175_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5a051a1b0b052a051a1b5a0b5b2a5b0a5ba75b052))).map Grid.toRows)
private def box30328_8_gram176_run0 : Option (Grid 12) := box30328_8_gram176_run0Rows.map Grid.ofRows
private theorem box30328_8_gram176_run0_eq : (box30328_8_gram175_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5a051a1b0b052a051a1b5a0b5b2a5b0a5ba75b052)) = box30328_8_gram176_run0 := by decide +kernel

private theorem box30328_8_gram176_run : box30328_8_gram175_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5a051a1b0b052a051a1b5a0b5b2a5b0a5ba75b052) = box30328_8_gram176_run0 :=
  box30328_8_gram176_run0_eq

private def box30328_8_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram176_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram176_left : Option (Grid 12) := box30328_8_gram176_leftRows.map Grid.ofRows
private theorem box30328_8_gram176_left_eq : splitChild? row30328Orientation.signs box30328_8_gram176_run0 0 0 0 5 (170285581321247) false = box30328_8_gram176_left := by decide +kernel

private def box30328_8_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram176_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram176_right : Option (Grid 12) := box30328_8_gram176_rightRows.map Grid.ofRows
private theorem box30328_8_gram176_right_eq : splitChild? row30328Orientation.signs box30328_8_gram176_run0 0 0 0 5 (170285581321247) true = box30328_8_gram176_right := by decide +kernel

private def box30328_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram176_left.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5a0b5b1a5b0a597a2a3726172b052a2b1a051ba21a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b571a5b0a5b1a2a6726072b052a2b1a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_8_gram177_run0 : Option (Grid 12) := box30328_8_gram177_run0Rows.map Grid.ofRows
private theorem box30328_8_gram177_run0_eq : (box30328_8_gram176_left.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5a0b5b1a5b0a597a2a3726172b052a2b1a051ba21a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b571a5b0a5b1a2a6726072b052a2b1a051ba21a1b0b2a02150)) = box30328_8_gram177_run0 := by decide +kernel

private def box30328_8_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram177_run0.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5))).map Grid.toRows)
private def box30328_8_gram177_run32 : Option (Grid 12) := box30328_8_gram177_run32Rows.map Grid.ofRows
private theorem box30328_8_gram177_run32_eq : (box30328_8_gram177_run0.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5)) = box30328_8_gram177_run32 := by decide +kernel

private def box30328_8_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram177_run32.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370))).map Grid.toRows)
private def box30328_8_gram177_run64 : Option (Grid 12) := box30328_8_gram177_run64Rows.map Grid.ofRows
private theorem box30328_8_gram177_run64_eq : (box30328_8_gram177_run32.bind (run row30328Orientation.signs 32 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370)) = box30328_8_gram177_run64 := by decide +kernel

private def box30328_8_gram177_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram177_run64.bind (run row30328Orientation.signs 13 0x20b6b0866085b26565838073865365b2637260728762b2617261))).map Grid.toRows)
private def box30328_8_gram177_run96 : Option (Grid 12) := box30328_8_gram177_run96Rows.map Grid.ofRows
private theorem box30328_8_gram177_run96_eq : (box30328_8_gram177_run64.bind (run row30328Orientation.signs 13 0x20b6b0866085b26565838073865365b2637260728762b2617261)) = box30328_8_gram177_run96 := by decide +kernel

private theorem box30328_8_gram177_run : box30328_8_gram176_left.bind (run row30328Orientation.signs 109 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5a0b5b1a5b0a597a2a3726172b052a2b1a051ba21a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b571a5b0a5b1a2a6726072b052a2b1a051ba21a1b0b2a02150) = box30328_8_gram177_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5a0b5b1a5b0a597a2a3726172b052a2b1a051ba21a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b571a5b0a5b1a2a6726072b052a2b1a051ba21a1b0b2a02150 box30328_8_gram177_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5 box30328_8_gram177_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370 box30328_8_gram177_run64_eq (box30328_8_gram177_run96_eq)))

def box30328_8_gram177 : Tree 12 := .close 109 0x20b6b0866085b26565838073865365b2637260728762b26172617621b2a072a032a086ba61a963b853b782b69176a0b5b1a5b0a58673a8538753a253825397a2a37263726172b052a051a6b0a1b071b0b2a082a072a032a0b370531061a963b853b79276a2b5a0b5b1a5b0a582738073a853875397a2a37291726072b05286b1a051ba21a1b0b2a072a032a0b37031705310a8b731b792a6a2b5a0b5b1a5b0a597a2a3726172b052a2b1a051ba21a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b571a5b0a5b1a2a6726072b052a2b1a051ba21a1b0b2a02150
private theorem box30328_8_gram177_checked : box30328_8_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram177_run (by decide +kernel)

private def box30328_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram176_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram178_run0 : Option (Grid 12) := box30328_8_gram178_run0Rows.map Grid.ofRows
private theorem box30328_8_gram178_run0_eq : (box30328_8_gram176_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram178_run0 := by decide +kernel

private theorem box30328_8_gram178_run : box30328_8_gram176_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram178_run0 :=
  box30328_8_gram178_run0_eq

def box30328_8_gram178 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram178_checked : box30328_8_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram178_run (by decide +kernel)

def box30328_8_gram176 : Tree 12 := .split 25 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5a051a1b0b052a051a1b5a0b5b2a5b0a5ba75b052 0 5 (170285581321247) box30328_8_gram177 box30328_8_gram178
private theorem box30328_8_gram176_checked : box30328_8_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram176_run box30328_8_gram176_left_eq box30328_8_gram176_right_eq box30328_8_gram177_checked box30328_8_gram178_checked

private def box30328_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram175_right.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram179_run0 : Option (Grid 12) := box30328_8_gram179_run0Rows.map Grid.ofRows
private theorem box30328_8_gram179_run0_eq : (box30328_8_gram175_right.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_8_gram179_run0 := by decide +kernel

private def box30328_8_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram179_run0.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271))).map Grid.toRows)
private def box30328_8_gram179_run32 : Option (Grid 12) := box30328_8_gram179_run32Rows.map Grid.ofRows
private theorem box30328_8_gram179_run32_eq : (box30328_8_gram179_run0.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271)) = box30328_8_gram179_run32 := by decide +kernel

private def box30328_8_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram179_run32.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b3105310))).map Grid.toRows)
private def box30328_8_gram179_run64 : Option (Grid 12) := box30328_8_gram179_run64Rows.map Grid.ofRows
private theorem box30328_8_gram179_run64_eq : (box30328_8_gram179_run32.bind (run row30328Orientation.signs 32 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b3105310)) = box30328_8_gram179_run64 := by decide +kernel

private def box30328_8_gram179_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram179_run64.bind (run row30328Orientation.signs 3 0x708660856583))).map Grid.toRows)
private def box30328_8_gram179_run96 : Option (Grid 12) := box30328_8_gram179_run96Rows.map Grid.ofRows
private theorem box30328_8_gram179_run96_eq : (box30328_8_gram179_run64.bind (run row30328Orientation.signs 3 0x708660856583)) = box30328_8_gram179_run96 := by decide +kernel

private theorem box30328_8_gram179_run : box30328_8_gram175_right.bind (run row30328Orientation.signs 99 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_8_gram179_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_8_gram179_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271 box30328_8_gram179_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b3105310 box30328_8_gram179_run64_eq (box30328_8_gram179_run96_eq)))

def box30328_8_gram179 : Tree 12 := .close 99 0x7086608565837083807386535382876280528732653272a032a063b882b686738753a2538253a37232a063b853b7867382738753a372a051a1b072a032a0b3706370b310531063b8b3a26572a372a0726072b05286b1b071a051a1b071b0b2a072a032a03170a37261723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75
private theorem box30328_8_gram179_checked : box30328_8_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram179_run (by decide +kernel)

def box30328_8_gram175 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram176 box30328_8_gram179
private theorem box30328_8_gram175_checked : box30328_8_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram174_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram175_run box30328_8_gram175_left_eq box30328_8_gram175_right_eq box30328_8_gram176_checked box30328_8_gram179_checked

private theorem box30328_8_gram180_run : box30328_8_gram174_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram174_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram174_right

private def box30328_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_right 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram180_left : Option (Grid 12) := box30328_8_gram180_leftRows.map Grid.ofRows
private theorem box30328_8_gram180_left_eq : splitChild? row30328Orientation.signs box30328_8_gram174_right 0 0 5 7 (-182993752662158) false = box30328_8_gram180_left := by decide +kernel

private def box30328_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram174_right 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram180_right : Option (Grid 12) := box30328_8_gram180_rightRows.map Grid.ofRows
private theorem box30328_8_gram180_right_eq : splitChild? row30328Orientation.signs box30328_8_gram174_right 0 0 5 7 (-182993752662158) true = box30328_8_gram180_right := by decide +kernel

private def box30328_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram180_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram181_run0 : Option (Grid 12) := box30328_8_gram181_run0Rows.map Grid.ofRows
private theorem box30328_8_gram181_run0_eq : (box30328_8_gram180_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram181_run0 := by decide +kernel

private theorem box30328_8_gram181_run : box30328_8_gram180_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram181_run0 :=
  box30328_8_gram181_run0_eq

def box30328_8_gram181 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram181_checked : box30328_8_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram181_run (by decide +kernel)

private def box30328_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram180_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75))).map Grid.toRows)
private def box30328_8_gram182_run0 : Option (Grid 12) := box30328_8_gram182_run0Rows.map Grid.ofRows
private theorem box30328_8_gram182_run0_eq : (box30328_8_gram180_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75)) = box30328_8_gram182_run0 := by decide +kernel

private theorem box30328_8_gram182_run : box30328_8_gram180_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75) = box30328_8_gram182_run0 :=
  box30328_8_gram182_run0_eq

private def box30328_8_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram182_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram182_left : Option (Grid 12) := box30328_8_gram182_leftRows.map Grid.ofRows
private theorem box30328_8_gram182_left_eq : splitChild? row30328Orientation.signs box30328_8_gram182_run0 0 0 0 5 (170285581321247) false = box30328_8_gram182_left := by decide +kernel

private def box30328_8_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram182_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram182_right : Option (Grid 12) := box30328_8_gram182_rightRows.map Grid.ofRows
private theorem box30328_8_gram182_right_eq : splitChild? row30328Orientation.signs box30328_8_gram182_run0 0 0 0 5 (170285581321247) true = box30328_8_gram182_right := by decide +kernel

private def box30328_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram182_left.bind (run row30328Orientation.signs 32 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0b3703170a0b5b0a58073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_8_gram183_run0 : Option (Grid 12) := box30328_8_gram183_run0Rows.map Grid.ofRows
private theorem box30328_8_gram183_run0_eq : (box30328_8_gram182_left.bind (run row30328Orientation.signs 32 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0b3703170a0b5b0a58073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0)) = box30328_8_gram183_run0 := by decide +kernel

private def box30328_8_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram183_run0.bind (run row30328Orientation.signs 32 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0))).map Grid.toRows)
private def box30328_8_gram183_run32 : Option (Grid 12) := box30328_8_gram183_run32Rows.map Grid.ofRows
private theorem box30328_8_gram183_run32_eq : (box30328_8_gram183_run0.bind (run row30328Orientation.signs 32 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0)) = box30328_8_gram183_run32 := by decide +kernel

private def box30328_8_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram183_run32.bind (run row30328Orientation.signs 26 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b0))).map Grid.toRows)
private def box30328_8_gram183_run64 : Option (Grid 12) := box30328_8_gram183_run64Rows.map Grid.ofRows
private theorem box30328_8_gram183_run64_eq : (box30328_8_gram183_run32.bind (run row30328Orientation.signs 26 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b0)) = box30328_8_gram183_run64 := by decide +kernel

private theorem box30328_8_gram183_run : box30328_8_gram182_left.bind (run row30328Orientation.signs 90 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0b3703170a0b5b0a58073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0) = box30328_8_gram183_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0b3703170a0b5b0a58073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0 box30328_8_gram183_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0 box30328_8_gram183_run32_eq (box30328_8_gram183_run64_eq))

def box30328_8_gram183 : Tree 12 := .close 90 0x652060b865878073865387628052873272a032a0873063b882b680b6a0b5b0a580738753a2538253a37263726072b052a051a1b086a0b2a072a032a053b7a0b582738073a8538753a253a672a3726072b052b2a072a032a0b3705310a8b753b7a0b5b0a5a372b052a05187b0a1b0b2a072a032a0b3703170a0b5b0a58073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0
private theorem box30328_8_gram183_checked : box30328_8_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram183_run (by decide +kernel)

private def box30328_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram182_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram184_run0 : Option (Grid 12) := box30328_8_gram184_run0Rows.map Grid.ofRows
private theorem box30328_8_gram184_run0_eq : (box30328_8_gram182_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram184_run0 := by decide +kernel

private theorem box30328_8_gram184_run : box30328_8_gram182_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram184_run0 :=
  box30328_8_gram184_run0_eq

def box30328_8_gram184 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram184_checked : box30328_8_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram184_run (by decide +kernel)

def box30328_8_gram182 : Tree 12 := .split 19 0xb052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75 0 5 (170285581321247) box30328_8_gram183 box30328_8_gram184
private theorem box30328_8_gram182_checked : box30328_8_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram182_run box30328_8_gram182_left_eq box30328_8_gram182_right_eq box30328_8_gram183_checked box30328_8_gram184_checked

def box30328_8_gram180 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram181 box30328_8_gram182
private theorem box30328_8_gram180_checked : box30328_8_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram180_run box30328_8_gram180_left_eq box30328_8_gram180_right_eq box30328_8_gram181_checked box30328_8_gram182_checked

def box30328_8_gram174 : Tree 12 := .split 2 0x61202150 0 7 (88234466724835) box30328_8_gram175 box30328_8_gram180
private theorem box30328_8_gram174_checked : box30328_8_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram174_run box30328_8_gram174_left_eq box30328_8_gram174_right_eq box30328_8_gram175_checked box30328_8_gram180_checked

private def box30328_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram173_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_8_gram185_run0 : Option (Grid 12) := box30328_8_gram185_run0Rows.map Grid.ofRows
private theorem box30328_8_gram185_run0_eq : (box30328_8_gram173_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_8_gram185_run0 := by decide +kernel

private theorem box30328_8_gram185_run : box30328_8_gram173_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_8_gram185_run0 :=
  box30328_8_gram185_run0_eq

private def box30328_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram185_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram185_left : Option (Grid 12) := box30328_8_gram185_leftRows.map Grid.ofRows
private theorem box30328_8_gram185_left_eq : splitChild? row30328Orientation.signs box30328_8_gram185_run0 0 0 0 7 (88234466724835) false = box30328_8_gram185_left := by decide +kernel

private def box30328_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram185_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram185_right : Option (Grid 12) := box30328_8_gram185_rightRows.map Grid.ofRows
private theorem box30328_8_gram185_right_eq : splitChild? row30328Orientation.signs box30328_8_gram185_run0 0 0 0 7 (88234466724835) true = box30328_8_gram185_right := by decide +kernel

private def box30328_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram185_left.bind (run row30328Orientation.signs 1 0x7250))).map Grid.toRows)
private def box30328_8_gram186_run0 : Option (Grid 12) := box30328_8_gram186_run0Rows.map Grid.ofRows
private theorem box30328_8_gram186_run0_eq : (box30328_8_gram185_left.bind (run row30328Orientation.signs 1 0x7250)) = box30328_8_gram186_run0 := by decide +kernel

private theorem box30328_8_gram186_run : box30328_8_gram185_left.bind (run row30328Orientation.signs 1 0x7250) = box30328_8_gram186_run0 :=
  box30328_8_gram186_run0_eq

private def box30328_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram186_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram186_left : Option (Grid 12) := box30328_8_gram186_leftRows.map Grid.ofRows
private theorem box30328_8_gram186_left_eq : splitChild? row30328Orientation.signs box30328_8_gram186_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram186_left := by decide +kernel

private def box30328_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram186_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram186_right : Option (Grid 12) := box30328_8_gram186_rightRows.map Grid.ofRows
private theorem box30328_8_gram186_right_eq : splitChild? row30328Orientation.signs box30328_8_gram186_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram186_right := by decide +kernel

private def box30328_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram186_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram187_run0 : Option (Grid 12) := box30328_8_gram187_run0Rows.map Grid.ofRows
private theorem box30328_8_gram187_run0_eq : (box30328_8_gram186_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram187_run0 := by decide +kernel

private theorem box30328_8_gram187_run : box30328_8_gram186_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram187_run0 :=
  box30328_8_gram187_run0_eq

def box30328_8_gram187 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram187_checked : box30328_8_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram186_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram187_run (by decide +kernel)

private def box30328_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram186_right.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0b0a26372a051ba21a1b0b2a0327072b5a0b5b0a2b052b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_8_gram188_run0 : Option (Grid 12) := box30328_8_gram188_run0Rows.map Grid.ofRows
private theorem box30328_8_gram188_run0_eq : (box30328_8_gram186_right.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0b0a26372a051ba21a1b0b2a0327072b5a0b5b0a2b052b2a0a0b5b0a5ba75b075)) = box30328_8_gram188_run0 := by decide +kernel

private def box30328_8_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram188_run0.bind (run row30328Orientation.signs 15 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0))).map Grid.toRows)
private def box30328_8_gram188_run32 : Option (Grid 12) := box30328_8_gram188_run32Rows.map Grid.ofRows
private theorem box30328_8_gram188_run32_eq : (box30328_8_gram188_run0.bind (run row30328Orientation.signs 15 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0)) = box30328_8_gram188_run32 := by decide +kernel

private theorem box30328_8_gram188_run : box30328_8_gram186_right.bind (run row30328Orientation.signs 47 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0b0a26372a051ba21a1b0b2a0327072b5a0b5b0a2b052b2a0a0b5b0a5ba75b075) = box30328_8_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0b0a26372a051ba21a1b0b2a0327072b5a0b5b0a2b052b2a0a0b5b0a5ba75b075 box30328_8_gram188_run0_eq (box30328_8_gram188_run32_eq)

private def box30328_8_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram188_run32 0 0 0 5 (193728756920223) false).map Grid.toRows)
private def box30328_8_gram188_left : Option (Grid 12) := box30328_8_gram188_leftRows.map Grid.ofRows
private theorem box30328_8_gram188_left_eq : splitChild? row30328Orientation.signs box30328_8_gram188_run32 0 0 0 5 (193728756920223) false = box30328_8_gram188_left := by decide +kernel

private def box30328_8_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram188_run32 0 0 0 5 (193728756920223) true).map Grid.toRows)
private def box30328_8_gram188_right : Option (Grid 12) := box30328_8_gram188_rightRows.map Grid.ofRows
private theorem box30328_8_gram188_right_eq : splitChild? row30328Orientation.signs box30328_8_gram188_run32 0 0 0 5 (193728756920223) true = box30328_8_gram188_right := by decide +kernel

private def box30328_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram188_left.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a372617231726072b052a2b17251a051ba21a1b0b2a063703270531092a6a0b5b1a5b0a5a172317260727152b052a2b1b2717251a051ba21a6b0a1b053703270725071502150))).map Grid.toRows)
private def box30328_8_gram189_run0 : Option (Grid 12) := box30328_8_gram189_run0Rows.map Grid.ofRows
private theorem box30328_8_gram189_run0_eq : (box30328_8_gram188_left.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a372617231726072b052a2b17251a051ba21a1b0b2a063703270531092a6a0b5b1a5b0a5a172317260727152b052a2b1b2717251a051ba21a6b0a1b053703270725071502150)) = box30328_8_gram189_run0 := by decide +kernel

private def box30328_8_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram189_run0.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a37261723172))).map Grid.toRows)
private def box30328_8_gram189_run32 : Option (Grid 12) := box30328_8_gram189_run32Rows.map Grid.ofRows
private theorem box30328_8_gram189_run32_eq : (box30328_8_gram189_run0.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a37261723172)) = box30328_8_gram189_run32 := by decide +kernel

private def box30328_8_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram189_run32.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_8_gram189_run64 : Option (Grid 12) := box30328_8_gram189_run64Rows.map Grid.ofRows
private theorem box30328_8_gram189_run64_eq : (box30328_8_gram189_run32.bind (run row30328Orientation.signs 32 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a5)) = box30328_8_gram189_run64 := by decide +kernel

private def box30328_8_gram189_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram189_run64.bind (run row30328Orientation.signs 4 0x7261725171607630))).map Grid.toRows)
private def box30328_8_gram189_run96 : Option (Grid 12) := box30328_8_gram189_run96Rows.map Grid.ofRows
private theorem box30328_8_gram189_run96_eq : (box30328_8_gram189_run64.bind (run row30328Orientation.signs 4 0x7261725171607630)) = box30328_8_gram189_run96 := by decide +kernel

private theorem box30328_8_gram189_run : box30328_8_gram188_left.bind (run row30328Orientation.signs 100 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a372617231726072b052a2b17251a051ba21a1b0b2a063703270531092a6a0b5b1a5b0a5a172317260727152b052a2b1b2717251a051ba21a6b0a1b053703270725071502150) = box30328_8_gram189_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a372617231726072b052a2b17251a051ba21a1b0b2a063703270531092a6a0b5b1a5b0a5a172317260727152b052a2b1b2717251a051ba21a6b0a1b053703270725071502150 box30328_8_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a37261723172 box30328_8_gram189_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a5 box30328_8_gram189_run64_eq (box30328_8_gram189_run96_eq)))

def box30328_8_gram189 : Tree 12 := .close 100 0x726172517160763061a963b821768673875371a2a6725372a1729172617260727152a2b1b2617261a6b0a1b0b2a072a032a0b3706370b310531061a963b831b7a2b5a0b5b1a5b0a586738753a672a37291726072b052a051ba21a6b0a1b071b0b2a072a032a06370b310531063b892a6a2b5a0b5b1a5b0a58673875397a2b3a2a672a372617231726072b052a2b17251a051ba21a1b0b2a063703270531092a6a0b5b1a5b0a5a172317260727152b052a2b1b2717251a051ba21a6b0a1b053703270725071502150
private theorem box30328_8_gram189_checked : box30328_8_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram189_run (by decide +kernel)

private def box30328_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram188_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram190_run0 : Option (Grid 12) := box30328_8_gram190_run0Rows.map Grid.ofRows
private theorem box30328_8_gram190_run0_eq : (box30328_8_gram188_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram190_run0 := by decide +kernel

private theorem box30328_8_gram190_run : box30328_8_gram188_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram190_run0 :=
  box30328_8_gram190_run0_eq

def box30328_8_gram190 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram190_checked : box30328_8_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram190_run (by decide +kernel)

def box30328_8_gram188 : Tree 12 := .split 47 0x72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0b0a26372a051ba21a1b0b2a0327072b5a0b5b0a2b052b2a0a0b5b0a5ba75b075 0 5 (193728756920223) box30328_8_gram189 box30328_8_gram190
private theorem box30328_8_gram188_checked : box30328_8_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram188_run box30328_8_gram188_left_eq box30328_8_gram188_right_eq box30328_8_gram189_checked box30328_8_gram190_checked

def box30328_8_gram186 : Tree 12 := .split 1 0x7250 5 7 (-182993752662158) box30328_8_gram187 box30328_8_gram188
private theorem box30328_8_gram186_checked : box30328_8_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram186_run box30328_8_gram186_left_eq box30328_8_gram186_right_eq box30328_8_gram187_checked box30328_8_gram188_checked

private def box30328_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram185_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram191_run0 : Option (Grid 12) := box30328_8_gram191_run0Rows.map Grid.ofRows
private theorem box30328_8_gram191_run0_eq : (box30328_8_gram185_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram191_run0 := by decide +kernel

private theorem box30328_8_gram191_run : box30328_8_gram185_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram191_run0 :=
  box30328_8_gram191_run0_eq

def box30328_8_gram191 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram191_checked : box30328_8_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram191_run (by decide +kernel)

def box30328_8_gram185 : Tree 12 := .split 2 0x61202150 0 7 (88234466724835) box30328_8_gram186 box30328_8_gram191
private theorem box30328_8_gram185_checked : box30328_8_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram185_run box30328_8_gram185_left_eq box30328_8_gram185_right_eq box30328_8_gram186_checked box30328_8_gram191_checked

def box30328_8_gram173 : Tree 12 := .split 2 0xb2a5ba75 0 5 (182007169120735) box30328_8_gram174 box30328_8_gram185
theorem box30328_8_gram173_checked : box30328_8_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram172_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram173_run box30328_8_gram173_left_eq box30328_8_gram173_right_eq box30328_8_gram174_checked box30328_8_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

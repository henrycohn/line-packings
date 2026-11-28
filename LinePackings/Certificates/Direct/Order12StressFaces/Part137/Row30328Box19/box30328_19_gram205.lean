module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram141_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_19_gram205_run0 : Option (Grid 12) := box30328_19_gram205_run0Rows.map Grid.ofRows
private theorem box30328_19_gram205_run0_eq : (box30328_19_gram141_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_19_gram205_run0 := by decide +kernel

private theorem box30328_19_gram205_run : box30328_19_gram141_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_19_gram205_run0 :=
  box30328_19_gram205_run0_eq

private def box30328_19_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram205_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram205_left : Option (Grid 12) := box30328_19_gram205_leftRows.map Grid.ofRows
private theorem box30328_19_gram205_left_eq : splitChild? row30328Orientation.signs box30328_19_gram205_run0 0 0 0 5 (138624396537688) false = box30328_19_gram205_left := by decide +kernel

private def box30328_19_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram205_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram205_right : Option (Grid 12) := box30328_19_gram205_rightRows.map Grid.ofRows
private theorem box30328_19_gram205_right_eq : splitChild? row30328Orientation.signs box30328_19_gram205_run0 0 0 0 5 (138624396537688) true = box30328_19_gram205_right := by decide +kernel

private def box30328_19_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram205_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram206_run0 : Option (Grid 12) := box30328_19_gram206_run0Rows.map Grid.ofRows
private theorem box30328_19_gram206_run0_eq : (box30328_19_gram205_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram206_run0 := by decide +kernel

private theorem box30328_19_gram206_run : box30328_19_gram205_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram206_run0 :=
  box30328_19_gram206_run0_eq

private def box30328_19_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram206_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram206_left : Option (Grid 12) := box30328_19_gram206_leftRows.map Grid.ofRows
private theorem box30328_19_gram206_left_eq : splitChild? row30328Orientation.signs box30328_19_gram206_run0 0 0 0 7 (92719166090920) false = box30328_19_gram206_left := by decide +kernel

private def box30328_19_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram206_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram206_right : Option (Grid 12) := box30328_19_gram206_rightRows.map Grid.ofRows
private theorem box30328_19_gram206_right_eq : splitChild? row30328Orientation.signs box30328_19_gram206_run0 0 0 0 7 (92719166090920) true = box30328_19_gram206_right := by decide +kernel

private theorem box30328_19_gram207_run : box30328_19_gram206_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram206_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram206_left

private def box30328_19_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram206_left 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram207_left : Option (Grid 12) := box30328_19_gram207_leftRows.map Grid.ofRows
private theorem box30328_19_gram207_left_eq : splitChild? row30328Orientation.signs box30328_19_gram206_left 0 0 5 7 (-143714477694947) false = box30328_19_gram207_left := by decide +kernel

private def box30328_19_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram206_left 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram207_right : Option (Grid 12) := box30328_19_gram207_rightRows.map Grid.ofRows
private theorem box30328_19_gram207_right_eq : splitChild? row30328Orientation.signs box30328_19_gram206_left 0 0 5 7 (-143714477694947) true = box30328_19_gram207_right := by decide +kernel

private def box30328_19_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram207_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram208_run0 : Option (Grid 12) := box30328_19_gram208_run0Rows.map Grid.ofRows
private theorem box30328_19_gram208_run0_eq : (box30328_19_gram207_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_19_gram208_run0 := by decide +kernel

private theorem box30328_19_gram208_run : box30328_19_gram207_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_19_gram208_run0 :=
  box30328_19_gram208_run0_eq

def box30328_19_gram208 : Tree 12 := .close 18 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_19_gram208_checked : box30328_19_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram208_run (by decide +kernel)

private def box30328_19_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram207_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram209_run0 : Option (Grid 12) := box30328_19_gram209_run0Rows.map Grid.ofRows
private theorem box30328_19_gram209_run0_eq : (box30328_19_gram207_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_19_gram209_run0 := by decide +kernel

private theorem box30328_19_gram209_run : box30328_19_gram207_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75) = box30328_19_gram209_run0 :=
  box30328_19_gram209_run0_eq

def box30328_19_gram209 : Tree 12 := .close 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_19_gram209_checked : box30328_19_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram209_run (by decide +kernel)

def box30328_19_gram207 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram208 box30328_19_gram209
private theorem box30328_19_gram207_checked : box30328_19_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram207_run box30328_19_gram207_left_eq box30328_19_gram207_right_eq box30328_19_gram208_checked box30328_19_gram209_checked

private def box30328_19_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram206_right.bind (run row30328Orientation.signs 2 0x71207230))).map Grid.toRows)
private def box30328_19_gram210_run0 : Option (Grid 12) := box30328_19_gram210_run0Rows.map Grid.ofRows
private theorem box30328_19_gram210_run0_eq : (box30328_19_gram206_right.bind (run row30328Orientation.signs 2 0x71207230)) = box30328_19_gram210_run0 := by decide +kernel

private theorem box30328_19_gram210_run : box30328_19_gram206_right.bind (run row30328Orientation.signs 2 0x71207230) = box30328_19_gram210_run0 :=
  box30328_19_gram210_run0_eq

private def box30328_19_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram210_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram210_left : Option (Grid 12) := box30328_19_gram210_leftRows.map Grid.ofRows
private theorem box30328_19_gram210_left_eq : splitChild? row30328Orientation.signs box30328_19_gram210_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram210_left := by decide +kernel

private def box30328_19_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram210_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram210_right : Option (Grid 12) := box30328_19_gram210_rightRows.map Grid.ofRows
private theorem box30328_19_gram210_right_eq : splitChild? row30328Orientation.signs box30328_19_gram210_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram210_right := by decide +kernel

private def box30328_19_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram210_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram211_run0 : Option (Grid 12) := box30328_19_gram211_run0Rows.map Grid.ofRows
private theorem box30328_19_gram211_run0_eq : (box30328_19_gram210_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_19_gram211_run0 := by decide +kernel

private theorem box30328_19_gram211_run : box30328_19_gram210_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_19_gram211_run0 :=
  box30328_19_gram211_run0_eq

private def box30328_19_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram211_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram211_left : Option (Grid 12) := box30328_19_gram211_leftRows.map Grid.ofRows
private theorem box30328_19_gram211_left_eq : splitChild? row30328Orientation.signs box30328_19_gram211_run0 0 0 0 5 (127148088925996) false = box30328_19_gram211_left := by decide +kernel

private def box30328_19_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram211_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram211_right : Option (Grid 12) := box30328_19_gram211_rightRows.map Grid.ofRows
private theorem box30328_19_gram211_right_eq : splitChild? row30328Orientation.signs box30328_19_gram211_run0 0 0 0 5 (127148088925996) true = box30328_19_gram211_right := by decide +kernel

private def box30328_19_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram211_left.bind (run row30328Orientation.signs 32 0x6085607565838073865363725320321053b731b7b1a58675a175876565726072b3a071207210a0b7b0a772b571a5a372a172b052b271a051327071203120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_19_gram212_run0 : Option (Grid 12) := box30328_19_gram212_run0Rows.map Grid.ofRows
private theorem box30328_19_gram212_run0_eq : (box30328_19_gram211_left.bind (run row30328Orientation.signs 32 0x6085607565838073865363725320321053b731b7b1a58675a175876565726072b3a071207210a0b7b0a772b571a5a372a172b052b271a051327071203120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150)) = box30328_19_gram212_run0 := by decide +kernel

private def box30328_19_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram212_run0.bind (run row30328Orientation.signs 15 0x6085607565838073865363725320321053b731b7b1a58675a17587656572))).map Grid.toRows)
private def box30328_19_gram212_run32 : Option (Grid 12) := box30328_19_gram212_run32Rows.map Grid.ofRows
private theorem box30328_19_gram212_run32_eq : (box30328_19_gram212_run0.bind (run row30328Orientation.signs 15 0x6085607565838073865363725320321053b731b7b1a58675a17587656572)) = box30328_19_gram212_run32 := by decide +kernel

private theorem box30328_19_gram212_run : box30328_19_gram211_left.bind (run row30328Orientation.signs 47 0x6085607565838073865363725320321053b731b7b1a58675a175876565726072b3a071207210a0b7b0a772b571a5a372a172b052b271a051327071203120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150) = box30328_19_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x6085607565838073865363725320321053b731b7b1a58675a175876565726072b3a071207210a0b7b0a772b571a5a372a172b052b271a051327071203120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150 box30328_19_gram212_run0_eq (box30328_19_gram212_run32_eq)

def box30328_19_gram212 : Tree 12 := .close 47 0x6085607565838073865363725320321053b731b7b1a58675a175876565726072b3a071207210a0b7b0a772b571a5a372a172b052b271a051327071203120721072b571a5a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150
private theorem box30328_19_gram212_checked : box30328_19_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram211_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram212_run (by decide +kernel)

private def box30328_19_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram211_right.bind (run row30328Orientation.signs 3 0x72a0a0512150))).map Grid.toRows)
private def box30328_19_gram213_run0 : Option (Grid 12) := box30328_19_gram213_run0Rows.map Grid.ofRows
private theorem box30328_19_gram213_run0_eq : (box30328_19_gram211_right.bind (run row30328Orientation.signs 3 0x72a0a0512150)) = box30328_19_gram213_run0 := by decide +kernel

private theorem box30328_19_gram213_run : box30328_19_gram211_right.bind (run row30328Orientation.signs 3 0x72a0a0512150) = box30328_19_gram213_run0 :=
  box30328_19_gram213_run0_eq

private def box30328_19_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram213_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram213_left : Option (Grid 12) := box30328_19_gram213_leftRows.map Grid.ofRows
private theorem box30328_19_gram213_left_eq : splitChild? row30328Orientation.signs box30328_19_gram213_run0 0 0 0 7 (104195473702612) false = box30328_19_gram213_left := by decide +kernel

private def box30328_19_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram213_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram213_right : Option (Grid 12) := box30328_19_gram213_rightRows.map Grid.ofRows
private theorem box30328_19_gram213_right_eq : splitChild? row30328Orientation.signs box30328_19_gram213_run0 0 0 0 7 (104195473702612) true = box30328_19_gram213_right := by decide +kernel

private def box30328_19_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram213_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052b271a051a1207120a0b772b5b052b27171207210))).map Grid.toRows)
private def box30328_19_gram214_run0 : Option (Grid 12) := box30328_19_gram214_run0Rows.map Grid.ofRows
private theorem box30328_19_gram214_run0_eq : (box30328_19_gram213_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052b271a051a1207120a0b772b5b052b27171207210)) = box30328_19_gram214_run0 := by decide +kernel

private theorem box30328_19_gram214_run : box30328_19_gram213_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052b271a051a1207120a0b772b5b052b27171207210) = box30328_19_gram214_run0 :=
  box30328_19_gram214_run0_eq

def box30328_19_gram214 : Tree 12 := .close 14 0xb0a7b075a075b052b271a051a1207120a0b772b5b052b27171207210
private theorem box30328_19_gram214_checked : box30328_19_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram213_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram214_run (by decide +kernel)

private def box30328_19_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram213_right.bind (run row30328Orientation.signs 32 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a3726372a07272a082305320321053b7a051b3a0317072b571a5a372a1723172a072b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230))).map Grid.toRows)
private def box30328_19_gram215_run0 : Option (Grid 12) := box30328_19_gram215_run0Rows.map Grid.ofRows
private theorem box30328_19_gram215_run0_eq : (box30328_19_gram213_right.bind (run row30328Orientation.signs 32 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a3726372a07272a082305320321053b7a051b3a0317072b571a5a372a1723172a072b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230)) = box30328_19_gram215_run0 := by decide +kernel

private def box30328_19_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram215_run0.bind (run row30328Orientation.signs 22 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a372))).map Grid.toRows)
private def box30328_19_gram215_run32 : Option (Grid 12) := box30328_19_gram215_run32Rows.map Grid.ofRows
private theorem box30328_19_gram215_run32_eq : (box30328_19_gram215_run0.bind (run row30328Orientation.signs 22 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a372)) = box30328_19_gram215_run32 := by decide +kernel

private theorem box30328_19_gram215_run : box30328_19_gram213_right.bind (run row30328Orientation.signs 54 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a3726372a07272a082305320321053b7a051b3a0317072b571a5a372a1723172a072b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230) = box30328_19_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a3726372a07272a082305320321053b7a051b3a0317072b571a5a372a1723172a072b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230 box30328_19_gram215_run0_eq (box30328_19_gram215_run32_eq)

def box30328_19_gram215 : Tree 12 := .close 54 0x768386738762873286ba63b882b687a38673a853a3726372873272a063b8a8b782b686738753a2538253a3726372a07272a082305320321053b7a051b3a0317072b571a5a372a1723172a072b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230
private theorem box30328_19_gram215_checked : box30328_19_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram215_run (by decide +kernel)

def box30328_19_gram213 : Tree 12 := .split 3 0x72a0a0512150 0 7 (104195473702612) box30328_19_gram214 box30328_19_gram215
private theorem box30328_19_gram213_checked : box30328_19_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram213_run box30328_19_gram213_left_eq box30328_19_gram213_right_eq box30328_19_gram214_checked box30328_19_gram215_checked

def box30328_19_gram211 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127148088925996) box30328_19_gram212 box30328_19_gram213
private theorem box30328_19_gram211_checked : box30328_19_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram211_run box30328_19_gram211_left_eq box30328_19_gram211_right_eq box30328_19_gram212_checked box30328_19_gram213_checked

private def box30328_19_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram210_right.bind (run row30328Orientation.signs 19 0x50a7a075a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7b052a051a1b771a5ba75))).map Grid.toRows)
private def box30328_19_gram216_run0 : Option (Grid 12) := box30328_19_gram216_run0Rows.map Grid.ofRows
private theorem box30328_19_gram216_run0_eq : (box30328_19_gram210_right.bind (run row30328Orientation.signs 19 0x50a7a075a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7b052a051a1b771a5ba75)) = box30328_19_gram216_run0 := by decide +kernel

private theorem box30328_19_gram216_run : box30328_19_gram210_right.bind (run row30328Orientation.signs 19 0x50a7a075a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7b052a051a1b771a5ba75) = box30328_19_gram216_run0 :=
  box30328_19_gram216_run0_eq

def box30328_19_gram216 : Tree 12 := .close 19 0x50a7a075a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7b052a051a1b771a5ba75
private theorem box30328_19_gram216_checked : box30328_19_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram216_run (by decide +kernel)

def box30328_19_gram210 : Tree 12 := .split 2 0x71207230 5 7 (-143714477694947) box30328_19_gram211 box30328_19_gram216
private theorem box30328_19_gram210_checked : box30328_19_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram210_run box30328_19_gram210_left_eq box30328_19_gram210_right_eq box30328_19_gram211_checked box30328_19_gram216_checked

def box30328_19_gram206 : Tree 12 := .split 1 0x2150 0 7 (92719166090920) box30328_19_gram207 box30328_19_gram210
private theorem box30328_19_gram206_checked : box30328_19_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram206_run box30328_19_gram206_left_eq box30328_19_gram206_right_eq box30328_19_gram207_checked box30328_19_gram210_checked

private def box30328_19_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram205_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram217_run0 : Option (Grid 12) := box30328_19_gram217_run0Rows.map Grid.ofRows
private theorem box30328_19_gram217_run0_eq : (box30328_19_gram205_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram217_run0 := by decide +kernel

private theorem box30328_19_gram217_run : box30328_19_gram205_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram217_run0 :=
  box30328_19_gram217_run0_eq

private def box30328_19_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram217_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram217_left : Option (Grid 12) := box30328_19_gram217_leftRows.map Grid.ofRows
private theorem box30328_19_gram217_left_eq : splitChild? row30328Orientation.signs box30328_19_gram217_run0 0 0 0 7 (92719166090920) false = box30328_19_gram217_left := by decide +kernel

private def box30328_19_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram217_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram217_right : Option (Grid 12) := box30328_19_gram217_rightRows.map Grid.ofRows
private theorem box30328_19_gram217_right_eq : splitChild? row30328Orientation.signs box30328_19_gram217_run0 0 0 0 7 (92719166090920) true = box30328_19_gram217_right := by decide +kernel

private theorem box30328_19_gram218_run : box30328_19_gram217_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram217_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram217_left

private def box30328_19_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram217_left 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram218_left : Option (Grid 12) := box30328_19_gram218_leftRows.map Grid.ofRows
private theorem box30328_19_gram218_left_eq : splitChild? row30328Orientation.signs box30328_19_gram217_left 0 0 5 7 (-143714477694947) false = box30328_19_gram218_left := by decide +kernel

private def box30328_19_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram217_left 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram218_right : Option (Grid 12) := box30328_19_gram218_rightRows.map Grid.ofRows
private theorem box30328_19_gram218_right_eq : splitChild? row30328Orientation.signs box30328_19_gram217_left 0 0 5 7 (-143714477694947) true = box30328_19_gram218_right := by decide +kernel

private def box30328_19_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram218_left.bind (run row30328Orientation.signs 32 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b052b271b071a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram219_run0 : Option (Grid 12) := box30328_19_gram219_run0Rows.map Grid.ofRows
private theorem box30328_19_gram219_run0_eq : (box30328_19_gram218_left.bind (run row30328Orientation.signs 32 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b052b271b071a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_19_gram219_run0 := by decide +kernel

private def box30328_19_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram219_run0.bind (run row30328Orientation.signs 32 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052))).map Grid.toRows)
private def box30328_19_gram219_run32 : Option (Grid 12) := box30328_19_gram219_run32Rows.map Grid.ofRows
private theorem box30328_19_gram219_run32_eq : (box30328_19_gram219_run0.bind (run row30328Orientation.signs 32 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052)) = box30328_19_gram219_run32 := by decide +kernel

private def box30328_19_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram219_run32.bind (run row30328Orientation.signs 22 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70))).map Grid.toRows)
private def box30328_19_gram219_run64 : Option (Grid 12) := box30328_19_gram219_run64Rows.map Grid.ofRows
private theorem box30328_19_gram219_run64_eq : (box30328_19_gram219_run32.bind (run row30328Orientation.signs 22 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70)) = box30328_19_gram219_run64 := by decide +kernel

private theorem box30328_19_gram219_run : box30328_19_gram218_left.bind (run row30328Orientation.signs 86 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b052b271b071a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_19_gram219_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b052b271b071a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_19_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052 box30328_19_gram219_run32_eq (box30328_19_gram219_run64_eq))

def box30328_19_gram219 : Tree 12 := .close 86 0x7680876087308630762063b860b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b052b271b071a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_19_gram219_checked : box30328_19_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram219_run (by decide +kernel)

private def box30328_19_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram218_right.bind (run row30328Orientation.signs 19 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram220_run0 : Option (Grid 12) := box30328_19_gram220_run0Rows.map Grid.ofRows
private theorem box30328_19_gram220_run0_eq : (box30328_19_gram218_right.bind (run row30328Orientation.signs 19 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_19_gram220_run0 := by decide +kernel

private theorem box30328_19_gram220_run : box30328_19_gram218_right.bind (run row30328Orientation.signs 19 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_19_gram220_run0 :=
  box30328_19_gram220_run0_eq

def box30328_19_gram220 : Tree 12 := .close 19 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_19_gram220_checked : box30328_19_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram220_run (by decide +kernel)

def box30328_19_gram218 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram219 box30328_19_gram220
private theorem box30328_19_gram218_checked : box30328_19_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram218_run box30328_19_gram218_left_eq box30328_19_gram218_right_eq box30328_19_gram219_checked box30328_19_gram220_checked

private def box30328_19_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram217_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_19_gram221_run0 : Option (Grid 12) := box30328_19_gram221_run0Rows.map Grid.ofRows
private theorem box30328_19_gram221_run0_eq : (box30328_19_gram217_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_19_gram221_run0 := by decide +kernel

private theorem box30328_19_gram221_run : box30328_19_gram217_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_19_gram221_run0 :=
  box30328_19_gram221_run0_eq

private def box30328_19_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram221_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram221_left : Option (Grid 12) := box30328_19_gram221_leftRows.map Grid.ofRows
private theorem box30328_19_gram221_left_eq : splitChild? row30328Orientation.signs box30328_19_gram221_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram221_left := by decide +kernel

private def box30328_19_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram221_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram221_right : Option (Grid 12) := box30328_19_gram221_rightRows.map Grid.ofRows
private theorem box30328_19_gram221_right_eq : splitChild? row30328Orientation.signs box30328_19_gram221_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram221_right := by decide +kernel

private def box30328_19_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram221_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram222_run0 : Option (Grid 12) := box30328_19_gram222_run0Rows.map Grid.ofRows
private theorem box30328_19_gram222_run0_eq : (box30328_19_gram221_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_19_gram222_run0 := by decide +kernel

private theorem box30328_19_gram222_run : box30328_19_gram221_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_19_gram222_run0 :=
  box30328_19_gram222_run0_eq

private def box30328_19_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram222_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram222_left : Option (Grid 12) := box30328_19_gram222_leftRows.map Grid.ofRows
private theorem box30328_19_gram222_left_eq : splitChild? row30328Orientation.signs box30328_19_gram222_run0 0 0 0 5 (150100704149380) false = box30328_19_gram222_left := by decide +kernel

private def box30328_19_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram222_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram222_right : Option (Grid 12) := box30328_19_gram222_rightRows.map Grid.ofRows
private theorem box30328_19_gram222_right_eq : splitChild? row30328Orientation.signs box30328_19_gram222_run0 0 0 0 5 (150100704149380) true = box30328_19_gram222_right := by decide +kernel

private def box30328_19_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram222_left.bind (run row30328Orientation.signs 32 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram223_run0 : Option (Grid 12) := box30328_19_gram223_run0Rows.map Grid.ofRows
private theorem box30328_19_gram223_run0_eq : (box30328_19_gram222_left.bind (run row30328Orientation.signs 32 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_19_gram223_run0 := by decide +kernel

private def box30328_19_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram223_run0.bind (run row30328Orientation.signs 32 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051))).map Grid.toRows)
private def box30328_19_gram223_run32 : Option (Grid 12) := box30328_19_gram223_run32Rows.map Grid.ofRows
private theorem box30328_19_gram223_run32_eq : (box30328_19_gram223_run0.bind (run row30328Orientation.signs 32 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051)) = box30328_19_gram223_run32 := by decide +kernel

private def box30328_19_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram223_run32.bind (run row30328Orientation.signs 31 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672))).map Grid.toRows)
private def box30328_19_gram223_run64 : Option (Grid 12) := box30328_19_gram223_run64Rows.map Grid.ofRows
private theorem box30328_19_gram223_run64_eq : (box30328_19_gram223_run32.bind (run row30328Orientation.signs 31 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672)) = box30328_19_gram223_run64 := by decide +kernel

private theorem box30328_19_gram223_run : box30328_19_gram222_left.bind (run row30328Orientation.signs 95 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_19_gram223_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_19_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051 box30328_19_gram223_run32_eq (box30328_19_gram223_run64_eq))

def box30328_19_gram223 : Tree 12 := .close 95 0x8073876280527632825063b882b680b68673807363728762b07186a072a063b882b680a3a853a2538253a37286a072a082a382738073a8538753a253a672a37253103210a8b7875372a03170531053b73172a0726072a05171b0b3a072a0a372a172a072b271b071a05172a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_19_gram223_checked : box30328_19_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram223_run (by decide +kernel)

private def box30328_19_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram222_right.bind (run row30328Orientation.signs 32 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072b052b271a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_19_gram224_run0 : Option (Grid 12) := box30328_19_gram224_run0Rows.map Grid.ofRows
private theorem box30328_19_gram224_run0_eq : (box30328_19_gram222_right.bind (run row30328Orientation.signs 32 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072b052b271a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_19_gram224_run0 := by decide +kernel

private def box30328_19_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram224_run0.bind (run row30328Orientation.signs 20 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072))).map Grid.toRows)
private def box30328_19_gram224_run32 : Option (Grid 12) := box30328_19_gram224_run32Rows.map Grid.ofRows
private theorem box30328_19_gram224_run32_eq : (box30328_19_gram224_run0.bind (run row30328Orientation.signs 20 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072)) = box30328_19_gram224_run32 := by decide +kernel

private theorem box30328_19_gram224_run : box30328_19_gram222_right.bind (run row30328Orientation.signs 52 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072b052b271a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_19_gram224_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072b052b271a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_19_gram224_run0_eq (box30328_19_gram224_run32_eq)

private def box30328_19_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram224_run32 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram224_left : Option (Grid 12) := box30328_19_gram224_leftRows.map Grid.ofRows
private theorem box30328_19_gram224_left_eq : splitChild? row30328Orientation.signs box30328_19_gram224_run32 0 0 0 7 (104195473702612) false = box30328_19_gram224_left := by decide +kernel

private def box30328_19_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram224_run32 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram224_right : Option (Grid 12) := box30328_19_gram224_rightRows.map Grid.ofRows
private theorem box30328_19_gram224_right_eq : splitChild? row30328Orientation.signs box30328_19_gram224_run32 0 0 0 7 (104195473702612) true = box30328_19_gram224_right := by decide +kernel

private def box30328_19_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram224_left.bind (run row30328Orientation.signs 22 0x80738762805282b686538253657286a065a082a072a0531082b6a2b5a853a372a0726072b27171b072a03170))).map Grid.toRows)
private def box30328_19_gram225_run0 : Option (Grid 12) := box30328_19_gram225_run0Rows.map Grid.ofRows
private theorem box30328_19_gram225_run0_eq : (box30328_19_gram224_left.bind (run row30328Orientation.signs 22 0x80738762805282b686538253657286a065a082a072a0531082b6a2b5a853a372a0726072b27171b072a03170)) = box30328_19_gram225_run0 := by decide +kernel

private theorem box30328_19_gram225_run : box30328_19_gram224_left.bind (run row30328Orientation.signs 22 0x80738762805282b686538253657286a065a082a072a0531082b6a2b5a853a372a0726072b27171b072a03170) = box30328_19_gram225_run0 :=
  box30328_19_gram225_run0_eq

def box30328_19_gram225 : Tree 12 := .close 22 0x80738762805282b686538253657286a065a082a072a0531082b6a2b5a853a372a0726072b27171b072a03170
private theorem box30328_19_gram225_checked : box30328_19_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram225_run (by decide +kernel)

private def box30328_19_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram224_right.bind (run row30328Orientation.signs 21 0x852082b680738672876280528732873082b6867387538253805282305310321082b68673807363703170))).map Grid.toRows)
private def box30328_19_gram226_run0 : Option (Grid 12) := box30328_19_gram226_run0Rows.map Grid.ofRows
private theorem box30328_19_gram226_run0_eq : (box30328_19_gram224_right.bind (run row30328Orientation.signs 21 0x852082b680738672876280528732873082b6867387538253805282305310321082b68673807363703170)) = box30328_19_gram226_run0 := by decide +kernel

private theorem box30328_19_gram226_run : box30328_19_gram224_right.bind (run row30328Orientation.signs 21 0x852082b680738672876280528732873082b6867387538253805282305310321082b68673807363703170) = box30328_19_gram226_run0 :=
  box30328_19_gram226_run0_eq

def box30328_19_gram226 : Tree 12 := .close 21 0x852082b680738672876280528732873082b6867387538253805282305310321082b68673807363703170
private theorem box30328_19_gram226_checked : box30328_19_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram226_run (by decide +kernel)

def box30328_19_gram224 : Tree 12 := .split 52 0x63b886a0b3a0a853a672a3726372a8b780738753531032103170317271b072a032a0a0b5a3726072b052b271a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (104195473702612) box30328_19_gram225 box30328_19_gram226
private theorem box30328_19_gram224_checked : box30328_19_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram224_run box30328_19_gram224_left_eq box30328_19_gram224_right_eq box30328_19_gram225_checked box30328_19_gram226_checked

def box30328_19_gram222 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (150100704149380) box30328_19_gram223 box30328_19_gram224
private theorem box30328_19_gram222_checked : box30328_19_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram222_run box30328_19_gram222_left_eq box30328_19_gram222_right_eq box30328_19_gram223_checked box30328_19_gram224_checked

private def box30328_19_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram221_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75))).map Grid.toRows)
private def box30328_19_gram227_run0 : Option (Grid 12) := box30328_19_gram227_run0Rows.map Grid.ofRows
private theorem box30328_19_gram227_run0_eq : (box30328_19_gram221_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75)) = box30328_19_gram227_run0 := by decide +kernel

private theorem box30328_19_gram227_run : box30328_19_gram221_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75) = box30328_19_gram227_run0 :=
  box30328_19_gram227_run0_eq

private def box30328_19_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram227_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram227_left : Option (Grid 12) := box30328_19_gram227_leftRows.map Grid.ofRows
private theorem box30328_19_gram227_left_eq : splitChild? row30328Orientation.signs box30328_19_gram227_run0 0 0 0 5 (150100704149380) false = box30328_19_gram227_left := by decide +kernel

private def box30328_19_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram227_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram227_right : Option (Grid 12) := box30328_19_gram227_rightRows.map Grid.ofRows
private theorem box30328_19_gram227_right_eq : splitChild? row30328Orientation.signs box30328_19_gram227_run0 0 0 0 5 (150100704149380) true = box30328_19_gram227_right := by decide +kernel

private def box30328_19_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram227_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_19_gram228_run0 : Option (Grid 12) := box30328_19_gram228_run0Rows.map Grid.ofRows
private theorem box30328_19_gram228_run0_eq : (box30328_19_gram227_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_19_gram228_run0 := by decide +kernel

private theorem box30328_19_gram228_run : box30328_19_gram227_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_19_gram228_run0 :=
  box30328_19_gram228_run0_eq

private def box30328_19_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram228_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram228_left : Option (Grid 12) := box30328_19_gram228_leftRows.map Grid.ofRows
private theorem box30328_19_gram228_left_eq : splitChild? row30328Orientation.signs box30328_19_gram228_run0 0 0 0 7 (104195473702612) false = box30328_19_gram228_left := by decide +kernel

private def box30328_19_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram228_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram228_right : Option (Grid 12) := box30328_19_gram228_rightRows.map Grid.ofRows
private theorem box30328_19_gram228_right_eq : splitChild? row30328Orientation.signs box30328_19_gram228_run0 0 0 0 7 (104195473702612) true = box30328_19_gram228_right := by decide +kernel

private def box30328_19_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram228_left.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a57120))).map Grid.toRows)
private def box30328_19_gram229_run0 : Option (Grid 12) := box30328_19_gram229_run0Rows.map Grid.ofRows
private theorem box30328_19_gram229_run0_eq : (box30328_19_gram228_left.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a57120)) = box30328_19_gram229_run0 := by decide +kernel

private theorem box30328_19_gram229_run : box30328_19_gram228_left.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a57120) = box30328_19_gram229_run0 :=
  box30328_19_gram229_run0_eq

def box30328_19_gram229 : Tree 12 := .close 9 0xb0a7a075b052a051b210a1b7b0a771a57120
private theorem box30328_19_gram229_checked : box30328_19_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram229_run (by decide +kernel)

private def box30328_19_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram228_right.bind (run row30328Orientation.signs 32 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0a370531063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a120a0b7a2b572b5b05271203120b210b0a7a073))).map Grid.toRows)
private def box30328_19_gram230_run0 : Option (Grid 12) := box30328_19_gram230_run0Rows.map Grid.ofRows
private theorem box30328_19_gram230_run0_eq : (box30328_19_gram228_right.bind (run row30328Orientation.signs 32 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0a370531063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a120a0b7a2b572b5b05271203120b210b0a7a073)) = box30328_19_gram230_run0 := by decide +kernel

private def box30328_19_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram230_run0.bind (run row30328Orientation.signs 15 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0))).map Grid.toRows)
private def box30328_19_gram230_run32 : Option (Grid 12) := box30328_19_gram230_run32Rows.map Grid.ofRows
private theorem box30328_19_gram230_run32_eq : (box30328_19_gram230_run0.bind (run row30328Orientation.signs 15 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0)) = box30328_19_gram230_run32 := by decide +kernel

private theorem box30328_19_gram230_run : box30328_19_gram228_right.bind (run row30328Orientation.signs 47 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0a370531063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a120a0b7a2b572b5b05271203120b210b0a7a073) = box30328_19_gram230_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0a370531063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a120a0b7a2b572b5b05271203120b210b0a7a073 box30328_19_gram230_run0_eq (box30328_19_gram230_run32_eq)

def box30328_19_gram230 : Tree 12 := .close 47 0x60b880b6607580a365838073a85386536572a37263725372607272a032a0a370531063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a05171b0b3a0b2a072a0a370a120a0b7a2b572b5b05271203120b210b0a7a073
private theorem box30328_19_gram230_checked : box30328_19_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram230_run (by decide +kernel)

def box30328_19_gram228 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (104195473702612) box30328_19_gram229 box30328_19_gram230
private theorem box30328_19_gram228_checked : box30328_19_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram227_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram228_run box30328_19_gram228_left_eq box30328_19_gram228_right_eq box30328_19_gram229_checked box30328_19_gram230_checked

private def box30328_19_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram227_right.bind (run row30328Orientation.signs 5 0x72a0a0b571a5a1522150))).map Grid.toRows)
private def box30328_19_gram231_run0 : Option (Grid 12) := box30328_19_gram231_run0Rows.map Grid.ofRows
private theorem box30328_19_gram231_run0_eq : (box30328_19_gram227_right.bind (run row30328Orientation.signs 5 0x72a0a0b571a5a1522150)) = box30328_19_gram231_run0 := by decide +kernel

private theorem box30328_19_gram231_run : box30328_19_gram227_right.bind (run row30328Orientation.signs 5 0x72a0a0b571a5a1522150) = box30328_19_gram231_run0 :=
  box30328_19_gram231_run0_eq

private def box30328_19_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram231_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram231_left : Option (Grid 12) := box30328_19_gram231_leftRows.map Grid.ofRows
private theorem box30328_19_gram231_left_eq : splitChild? row30328Orientation.signs box30328_19_gram231_run0 0 0 0 7 (104195473702612) false = box30328_19_gram231_left := by decide +kernel

private def box30328_19_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram231_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram231_right : Option (Grid 12) := box30328_19_gram231_rightRows.map Grid.ofRows
private theorem box30328_19_gram231_right_eq : splitChild? row30328Orientation.signs box30328_19_gram231_run0 0 0 0 7 (104195473702612) true = box30328_19_gram231_right := by decide +kernel

private def box30328_19_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram231_left.bind (run row30328Orientation.signs 32 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052a05187b0a1b0b3a072a032a0a3705320b210a0b7b0a7a2b572b5b1a5b052b271a051a12071207210a0b772b571a5b052b210a1b7b0a7b052b27172a032707120))).map Grid.toRows)
private def box30328_19_gram232_run0 : Option (Grid 12) := box30328_19_gram232_run0Rows.map Grid.ofRows
private theorem box30328_19_gram232_run0_eq : (box30328_19_gram231_left.bind (run row30328Orientation.signs 32 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052a05187b0a1b0b3a072a032a0a3705320b210a0b7b0a7a2b572b5b1a5b052b271a051a12071207210a0b772b571a5b052b210a1b7b0a7b052b27172a032707120)) = box30328_19_gram232_run0 := by decide +kernel

private def box30328_19_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram232_run0.bind (run row30328Orientation.signs 23 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052))).map Grid.toRows)
private def box30328_19_gram232_run32 : Option (Grid 12) := box30328_19_gram232_run32Rows.map Grid.ofRows
private theorem box30328_19_gram232_run32_eq : (box30328_19_gram232_run0.bind (run row30328Orientation.signs 23 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052)) = box30328_19_gram232_run32 := by decide +kernel

private theorem box30328_19_gram232_run : box30328_19_gram231_left.bind (run row30328Orientation.signs 55 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052a05187b0a1b0b3a072a032a0a3705320b210a0b7b0a7a2b572b5b1a5b052b271a051a12071207210a0b772b571a5b052b210a1b7b0a7b052b27172a032707120) = box30328_19_gram232_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052a05187b0a1b0b3a072a032a0a3705320b210a0b7b0a7a2b572b5b1a5b052b271a051a12071207210a0b772b571a5b052b210a1b7b0a7b052b27172a032707120 box30328_19_gram232_run0_eq (box30328_19_gram232_run32_eq)

def box30328_19_gram232 : Tree 12 := .close 55 0x8563538285726572637253728732763253a082a072a032a063b8a8b7a0b782b6a2b572b5867580736572a372b052a05187b0a1b0b3a072a032a0a3705320b210a0b7b0a7a2b572b5b1a5b052b271a051a12071207210a0b772b571a5b052b210a1b7b0a7b052b27172a032707120
private theorem box30328_19_gram232_checked : box30328_19_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram231_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram232_run (by decide +kernel)

private def box30328_19_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram231_right.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a03270a0b7b0a7a2b572b5b052b271a051a1b071b072a07120a0b772b571a5b052a1b0b2a0a0b7b052b210b0a7a073637232707230))).map Grid.toRows)
private def box30328_19_gram233_run0 : Option (Grid 12) := box30328_19_gram233_run0Rows.map Grid.ofRows
private theorem box30328_19_gram233_run0_eq : (box30328_19_gram231_right.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a03270a0b7b0a7a2b572b5b052b271a051a1b071b072a07120a0b772b571a5b052a1b0b2a0a0b7b052b210b0a7a073637232707230)) = box30328_19_gram233_run0 := by decide +kernel

private def box30328_19_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram233_run0.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172))).map Grid.toRows)
private def box30328_19_gram233_run32 : Option (Grid 12) := box30328_19_gram233_run32Rows.map Grid.ofRows
private theorem box30328_19_gram233_run32_eq : (box30328_19_gram233_run0.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172)) = box30328_19_gram233_run32 := by decide +kernel

private def box30328_19_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram233_run32.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_19_gram233_run64 : Option (Grid 12) := box30328_19_gram233_run64Rows.map Grid.ofRows
private theorem box30328_19_gram233_run64_eq : (box30328_19_gram233_run32.bind (run row30328Orientation.signs 1 0x8520)) = box30328_19_gram233_run64 := by decide +kernel

private theorem box30328_19_gram233_run : box30328_19_gram231_right.bind (run row30328Orientation.signs 65 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a03270a0b7b0a7a2b572b5b052b271a051a1b071b072a07120a0b772b571a5b052a1b0b2a0a0b7b052b210b0a7a073637232707230) = box30328_19_gram233_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a03270a0b7b0a7a2b572b5b052b271a051a1b071b072a07120a0b772b571a5b052a1b0b2a0a0b7b052b210b0a7a073637232707230 box30328_19_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172 box30328_19_gram233_run32_eq (box30328_19_gram233_run64_eq))

def box30328_19_gram233 : Tree 12 := .close 65 0x852082b680b680736073865382536532b07171b0637082305310321063b886758765807365726072b05272a03170b310a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a03270a0b7b0a7a2b572b5b052b271a051a1b071b072a07120a0b772b571a5b052a1b0b2a0a0b7b052b210b0a7a073637232707230
private theorem box30328_19_gram233_checked : box30328_19_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram233_run (by decide +kernel)

def box30328_19_gram231 : Tree 12 := .split 5 0x72a0a0b571a5a1522150 0 7 (104195473702612) box30328_19_gram232 box30328_19_gram233
private theorem box30328_19_gram231_checked : box30328_19_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram227_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram231_run box30328_19_gram231_left_eq box30328_19_gram231_right_eq box30328_19_gram232_checked box30328_19_gram233_checked

def box30328_19_gram227 : Tree 12 := .split 3 0x65a7b3a7ba75 0 5 (150100704149380) box30328_19_gram228 box30328_19_gram231
private theorem box30328_19_gram227_checked : box30328_19_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram227_run box30328_19_gram227_left_eq box30328_19_gram227_right_eq box30328_19_gram228_checked box30328_19_gram231_checked

def box30328_19_gram221 : Tree 12 := .split 2 0xa0737230 5 7 (-143714477694947) box30328_19_gram222 box30328_19_gram227
private theorem box30328_19_gram221_checked : box30328_19_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram217_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram221_run box30328_19_gram221_left_eq box30328_19_gram221_right_eq box30328_19_gram222_checked box30328_19_gram227_checked

def box30328_19_gram217 : Tree 12 := .split 1 0x2150 0 7 (92719166090920) box30328_19_gram218 box30328_19_gram221
private theorem box30328_19_gram217_checked : box30328_19_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram217_run box30328_19_gram217_left_eq box30328_19_gram217_right_eq box30328_19_gram218_checked box30328_19_gram221_checked

def box30328_19_gram205 : Tree 12 := .split 1 0x65a7 0 5 (138624396537688) box30328_19_gram206 box30328_19_gram217
theorem box30328_19_gram205_checked : box30328_19_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram205_run box30328_19_gram205_left_eq box30328_19_gram205_right_eq box30328_19_gram206_checked box30328_19_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

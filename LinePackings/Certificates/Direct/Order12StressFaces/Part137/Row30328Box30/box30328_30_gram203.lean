module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_30_gram203_run0 : Option (Grid 12) := box30328_30_gram203_run0Rows.map Grid.ofRows
private theorem box30328_30_gram203_run0_eq : (box30328_30_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_30_gram203_run0 := by decide +kernel

private theorem box30328_30_gram203_run : box30328_30_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_30_gram203_run0 :=
  box30328_30_gram203_run0_eq

private def box30328_30_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram203_run0 0 0 0 5 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram203_left : Option (Grid 12) := box30328_30_gram203_leftRows.map Grid.ofRows
private theorem box30328_30_gram203_left_eq : splitChild? row30328Orientation.signs box30328_30_gram203_run0 0 0 0 5 (97240534856990) false = box30328_30_gram203_left := by decide +kernel

private def box30328_30_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram203_run0 0 0 0 5 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram203_right : Option (Grid 12) := box30328_30_gram203_rightRows.map Grid.ofRows
private theorem box30328_30_gram203_right_eq : splitChild? row30328Orientation.signs box30328_30_gram203_run0 0 0 0 5 (97240534856990) true = box30328_30_gram203_right := by decide +kernel

private def box30328_30_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram203_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram204_run0 : Option (Grid 12) := box30328_30_gram204_run0Rows.map Grid.ofRows
private theorem box30328_30_gram204_run0_eq : (box30328_30_gram203_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram204_run0 := by decide +kernel

private theorem box30328_30_gram204_run : box30328_30_gram203_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram204_run0 :=
  box30328_30_gram204_run0_eq

private def box30328_30_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram204_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram204_left : Option (Grid 12) := box30328_30_gram204_leftRows.map Grid.ofRows
private theorem box30328_30_gram204_left_eq : splitChild? row30328Orientation.signs box30328_30_gram204_run0 0 0 0 7 (142149976792583) false = box30328_30_gram204_left := by decide +kernel

private def box30328_30_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram204_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram204_right : Option (Grid 12) := box30328_30_gram204_rightRows.map Grid.ofRows
private theorem box30328_30_gram204_right_eq : splitChild? row30328Orientation.signs box30328_30_gram204_run0 0 0 0 7 (142149976792583) true = box30328_30_gram204_right := by decide +kernel

private def box30328_30_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram204_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120))).map Grid.toRows)
private def box30328_30_gram205_run0 : Option (Grid 12) := box30328_30_gram205_run0Rows.map Grid.ofRows
private theorem box30328_30_gram205_run0_eq : (box30328_30_gram204_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120)) = box30328_30_gram205_run0 := by decide +kernel

private theorem box30328_30_gram205_run : box30328_30_gram204_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120) = box30328_30_gram205_run0 :=
  box30328_30_gram205_run0_eq

private def box30328_30_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram205_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram205_left : Option (Grid 12) := box30328_30_gram205_leftRows.map Grid.ofRows
private theorem box30328_30_gram205_left_eq : splitChild? row30328Orientation.signs box30328_30_gram205_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram205_left := by decide +kernel

private def box30328_30_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram205_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram205_right : Option (Grid 12) := box30328_30_gram205_rightRows.map Grid.ofRows
private theorem box30328_30_gram205_right_eq : splitChild? row30328Orientation.signs box30328_30_gram205_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram205_right := by decide +kernel

private def box30328_30_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram205_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_30_gram206_run0 : Option (Grid 12) := box30328_30_gram206_run0Rows.map Grid.ofRows
private theorem box30328_30_gram206_run0_eq : (box30328_30_gram205_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_30_gram206_run0 := by decide +kernel

private theorem box30328_30_gram206_run : box30328_30_gram205_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_30_gram206_run0 :=
  box30328_30_gram206_run0_eq

private def box30328_30_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram206_run0 0 0 0 5 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram206_left : Option (Grid 12) := box30328_30_gram206_leftRows.map Grid.ofRows
private theorem box30328_30_gram206_left_eq : splitChild? row30328Orientation.signs box30328_30_gram206_run0 0 0 0 5 (86013174373092) false = box30328_30_gram206_left := by decide +kernel

private def box30328_30_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram206_run0 0 0 0 5 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram206_right : Option (Grid 12) := box30328_30_gram206_rightRows.map Grid.ofRows
private theorem box30328_30_gram206_right_eq : splitChild? row30328Orientation.signs box30328_30_gram206_run0 0 0 0 5 (86013174373092) true = box30328_30_gram206_right := by decide +kernel

private theorem box30328_30_gram207_run : box30328_30_gram206_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram206_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram206_left

private def box30328_30_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram206_left 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram207_left : Option (Grid 12) := box30328_30_gram207_leftRows.map Grid.ofRows
private theorem box30328_30_gram207_left_eq : splitChild? row30328Orientation.signs box30328_30_gram206_left 0 0 0 7 (130922616308685) false = box30328_30_gram207_left := by decide +kernel

private def box30328_30_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram206_left 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram207_right : Option (Grid 12) := box30328_30_gram207_rightRows.map Grid.ofRows
private theorem box30328_30_gram207_right_eq : splitChild? row30328Orientation.signs box30328_30_gram206_left 0 0 0 7 (130922616308685) true = box30328_30_gram207_right := by decide +kernel

private def box30328_30_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram207_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_30_gram208_run0 : Option (Grid 12) := box30328_30_gram208_run0Rows.map Grid.ofRows
private theorem box30328_30_gram208_run0_eq : (box30328_30_gram207_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_30_gram208_run0 := by decide +kernel

private theorem box30328_30_gram208_run : box30328_30_gram207_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_30_gram208_run0 :=
  box30328_30_gram208_run0_eq

def box30328_30_gram208 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_30_gram208_checked : box30328_30_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram208_run (by decide +kernel)

private def box30328_30_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram207_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_30_gram209_run0 : Option (Grid 12) := box30328_30_gram209_run0Rows.map Grid.ofRows
private theorem box30328_30_gram209_run0_eq : (box30328_30_gram207_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_30_gram209_run0 := by decide +kernel

private theorem box30328_30_gram209_run : box30328_30_gram207_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_30_gram209_run0 :=
  box30328_30_gram209_run0_eq

def box30328_30_gram209 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_30_gram209_checked : box30328_30_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram209_run (by decide +kernel)

def box30328_30_gram207 : Tree 12 := .split 0 0x0 0 7 (130922616308685) box30328_30_gram208 box30328_30_gram209
private theorem box30328_30_gram207_checked : box30328_30_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram207_run box30328_30_gram207_left_eq box30328_30_gram207_right_eq box30328_30_gram208_checked box30328_30_gram209_checked

private def box30328_30_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram206_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_30_gram210_run0 : Option (Grid 12) := box30328_30_gram210_run0Rows.map Grid.ofRows
private theorem box30328_30_gram210_run0_eq : (box30328_30_gram206_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_30_gram210_run0 := by decide +kernel

private theorem box30328_30_gram210_run : box30328_30_gram206_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_30_gram210_run0 :=
  box30328_30_gram210_run0_eq

private def box30328_30_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram210_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram210_left : Option (Grid 12) := box30328_30_gram210_leftRows.map Grid.ofRows
private theorem box30328_30_gram210_left_eq : splitChild? row30328Orientation.signs box30328_30_gram210_run0 0 0 0 7 (130922616308685) false = box30328_30_gram210_left := by decide +kernel

private def box30328_30_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram210_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram210_right : Option (Grid 12) := box30328_30_gram210_rightRows.map Grid.ofRows
private theorem box30328_30_gram210_right_eq : splitChild? row30328Orientation.signs box30328_30_gram210_run0 0 0 0 7 (130922616308685) true = box30328_30_gram210_right := by decide +kernel

private def box30328_30_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram210_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120))).map Grid.toRows)
private def box30328_30_gram211_run0 : Option (Grid 12) := box30328_30_gram211_run0Rows.map Grid.ofRows
private theorem box30328_30_gram211_run0_eq : (box30328_30_gram210_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120)) = box30328_30_gram211_run0 := by decide +kernel

private theorem box30328_30_gram211_run : box30328_30_gram210_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120) = box30328_30_gram211_run0 :=
  box30328_30_gram211_run0_eq

def box30328_30_gram211 : Tree 12 := .close 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120
private theorem box30328_30_gram211_checked : box30328_30_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram211_run (by decide +kernel)

private def box30328_30_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram210_right.bind (run row30328Orientation.signs 20 0x735075305320321053b731b7b3a5b1a571a5a175a37272a071505320a1207120a072327072507230))).map Grid.toRows)
private def box30328_30_gram212_run0 : Option (Grid 12) := box30328_30_gram212_run0Rows.map Grid.ofRows
private theorem box30328_30_gram212_run0_eq : (box30328_30_gram210_right.bind (run row30328Orientation.signs 20 0x735075305320321053b731b7b3a5b1a571a5a175a37272a071505320a1207120a072327072507230)) = box30328_30_gram212_run0 := by decide +kernel

private theorem box30328_30_gram212_run : box30328_30_gram210_right.bind (run row30328Orientation.signs 20 0x735075305320321053b731b7b3a5b1a571a5a175a37272a071505320a1207120a072327072507230) = box30328_30_gram212_run0 :=
  box30328_30_gram212_run0_eq

def box30328_30_gram212 : Tree 12 := .close 20 0x735075305320321053b731b7b3a5b1a571a5a175a37272a071505320a1207120a072327072507230
private theorem box30328_30_gram212_checked : box30328_30_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram212_run (by decide +kernel)

def box30328_30_gram210 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (130922616308685) box30328_30_gram211 box30328_30_gram212
private theorem box30328_30_gram210_checked : box30328_30_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram210_run box30328_30_gram210_left_eq box30328_30_gram210_right_eq box30328_30_gram211_checked box30328_30_gram212_checked

def box30328_30_gram206 : Tree 12 := .split 1 0xba75 0 5 (86013174373092) box30328_30_gram207 box30328_30_gram210
private theorem box30328_30_gram206_checked : box30328_30_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram206_run box30328_30_gram206_left_eq box30328_30_gram206_right_eq box30328_30_gram207_checked box30328_30_gram210_checked

private def box30328_30_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram205_right.bind (run row30328Orientation.signs 15 0x705353705320321053b731b7b3a5b1a571a5a3b7a1b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_30_gram213_run0 : Option (Grid 12) := box30328_30_gram213_run0Rows.map Grid.ofRows
private theorem box30328_30_gram213_run0_eq : (box30328_30_gram205_right.bind (run row30328Orientation.signs 15 0x705353705320321053b731b7b3a5b1a571a5a3b7a1b7b3a7b3a571a5ba75)) = box30328_30_gram213_run0 := by decide +kernel

private theorem box30328_30_gram213_run : box30328_30_gram205_right.bind (run row30328Orientation.signs 15 0x705353705320321053b731b7b3a5b1a571a5a3b7a1b7b3a7b3a571a5ba75) = box30328_30_gram213_run0 :=
  box30328_30_gram213_run0_eq

def box30328_30_gram213 : Tree 12 := .close 15 0x705353705320321053b731b7b3a5b1a571a5a3b7a1b7b3a7b3a571a5ba75
private theorem box30328_30_gram213_checked : box30328_30_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram213_run (by decide +kernel)

def box30328_30_gram205 : Tree 12 := .split 8 0x5320a120312053a7a372a07232707120 5 7 (-150019060492472) box30328_30_gram206 box30328_30_gram213
private theorem box30328_30_gram205_checked : box30328_30_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram205_run box30328_30_gram205_left_eq box30328_30_gram205_right_eq box30328_30_gram206_checked box30328_30_gram213_checked

private def box30328_30_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram204_right.bind (run row30328Orientation.signs 21 0x8650805353b7b3a5a1325320a372a072607232707120312053a772a6a0738073a6726572a37232707230))).map Grid.toRows)
private def box30328_30_gram214_run0 : Option (Grid 12) := box30328_30_gram214_run0Rows.map Grid.ofRows
private theorem box30328_30_gram214_run0_eq : (box30328_30_gram204_right.bind (run row30328Orientation.signs 21 0x8650805353b7b3a5a1325320a372a072607232707120312053a772a6a0738073a6726572a37232707230)) = box30328_30_gram214_run0 := by decide +kernel

private theorem box30328_30_gram214_run : box30328_30_gram204_right.bind (run row30328Orientation.signs 21 0x8650805353b7b3a5a1325320a372a072607232707120312053a772a6a0738073a6726572a37232707230) = box30328_30_gram214_run0 :=
  box30328_30_gram214_run0_eq

private def box30328_30_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram214_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram214_left : Option (Grid 12) := box30328_30_gram214_leftRows.map Grid.ofRows
private theorem box30328_30_gram214_left_eq : splitChild? row30328Orientation.signs box30328_30_gram214_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram214_left := by decide +kernel

private def box30328_30_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram214_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram214_right : Option (Grid 12) := box30328_30_gram214_rightRows.map Grid.ofRows
private theorem box30328_30_gram214_right_eq : splitChild? row30328Orientation.signs box30328_30_gram214_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram214_right := by decide +kernel

private def box30328_30_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram214_left.bind (run row30328Orientation.signs 26 0x763063b8b3876072873286b032707260865087308230762082b680b6b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75))).map Grid.toRows)
private def box30328_30_gram215_run0 : Option (Grid 12) := box30328_30_gram215_run0Rows.map Grid.ofRows
private theorem box30328_30_gram215_run0_eq : (box30328_30_gram214_left.bind (run row30328Orientation.signs 26 0x763063b8b3876072873286b032707260865087308230762082b680b6b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75)) = box30328_30_gram215_run0 := by decide +kernel

private theorem box30328_30_gram215_run : box30328_30_gram214_left.bind (run row30328Orientation.signs 26 0x763063b8b3876072873286b032707260865087308230762082b680b6b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75) = box30328_30_gram215_run0 :=
  box30328_30_gram215_run0_eq

def box30328_30_gram215 : Tree 12 := .close 26 0x763063b8b3876072873286b032707260865087308230762082b680b6b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75
private theorem box30328_30_gram215_checked : box30328_30_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram215_run (by decide +kernel)

private def box30328_30_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram214_right.bind (run row30328Orientation.signs 24 0x5086857665736073875386538053637260727632653232a0a2305320321063b8a3b753b731b765a7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_30_gram216_run0 : Option (Grid 12) := box30328_30_gram216_run0Rows.map Grid.ofRows
private theorem box30328_30_gram216_run0_eq : (box30328_30_gram214_right.bind (run row30328Orientation.signs 24 0x5086857665736073875386538053637260727632653232a0a2305320321063b8a3b753b731b765a7b3a7b3a571a5ba75)) = box30328_30_gram216_run0 := by decide +kernel

private theorem box30328_30_gram216_run : box30328_30_gram214_right.bind (run row30328Orientation.signs 24 0x5086857665736073875386538053637260727632653232a0a2305320321063b8a3b753b731b765a7b3a7b3a571a5ba75) = box30328_30_gram216_run0 :=
  box30328_30_gram216_run0_eq

def box30328_30_gram216 : Tree 12 := .close 24 0x5086857665736073875386538053637260727632653232a0a2305320321063b8a3b753b731b765a7b3a7b3a571a5ba75
private theorem box30328_30_gram216_checked : box30328_30_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram216_run (by decide +kernel)

def box30328_30_gram214 : Tree 12 := .split 21 0x8650805353b7b3a5a1325320a372a072607232707120312053a772a6a0738073a6726572a37232707230 5 7 (-150019060492472) box30328_30_gram215 box30328_30_gram216
private theorem box30328_30_gram214_checked : box30328_30_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram214_run box30328_30_gram214_left_eq box30328_30_gram214_right_eq box30328_30_gram215_checked box30328_30_gram216_checked

def box30328_30_gram204 : Tree 12 := .split 1 0x2150 0 7 (142149976792583) box30328_30_gram205 box30328_30_gram214
private theorem box30328_30_gram204_checked : box30328_30_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram203_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram204_run box30328_30_gram204_left_eq box30328_30_gram204_right_eq box30328_30_gram205_checked box30328_30_gram214_checked

private theorem box30328_30_gram217_run : box30328_30_gram203_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram203_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram203_right

private def box30328_30_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram203_right 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram217_left : Option (Grid 12) := box30328_30_gram217_leftRows.map Grid.ofRows
private theorem box30328_30_gram217_left_eq : splitChild? row30328Orientation.signs box30328_30_gram203_right 0 0 0 7 (142149976792583) false = box30328_30_gram217_left := by decide +kernel

private def box30328_30_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram203_right 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram217_right : Option (Grid 12) := box30328_30_gram217_rightRows.map Grid.ofRows
private theorem box30328_30_gram217_right_eq : splitChild? row30328Orientation.signs box30328_30_gram203_right 0 0 0 7 (142149976792583) true = box30328_30_gram217_right := by decide +kernel

private def box30328_30_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram217_left.bind (run row30328Orientation.signs 3 0xa372a0723270))).map Grid.toRows)
private def box30328_30_gram218_run0 : Option (Grid 12) := box30328_30_gram218_run0Rows.map Grid.ofRows
private theorem box30328_30_gram218_run0_eq : (box30328_30_gram217_left.bind (run row30328Orientation.signs 3 0xa372a0723270)) = box30328_30_gram218_run0 := by decide +kernel

private theorem box30328_30_gram218_run : box30328_30_gram217_left.bind (run row30328Orientation.signs 3 0xa372a0723270) = box30328_30_gram218_run0 :=
  box30328_30_gram218_run0_eq

private def box30328_30_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram218_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram218_left : Option (Grid 12) := box30328_30_gram218_leftRows.map Grid.ofRows
private theorem box30328_30_gram218_left_eq : splitChild? row30328Orientation.signs box30328_30_gram218_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram218_left := by decide +kernel

private def box30328_30_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram218_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram218_right : Option (Grid 12) := box30328_30_gram218_rightRows.map Grid.ofRows
private theorem box30328_30_gram218_right_eq : splitChild? row30328Orientation.signs box30328_30_gram218_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram218_right := by decide +kernel

private def box30328_30_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram218_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_30_gram219_run0 : Option (Grid 12) := box30328_30_gram219_run0Rows.map Grid.ofRows
private theorem box30328_30_gram219_run0_eq : (box30328_30_gram218_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_30_gram219_run0 := by decide +kernel

private theorem box30328_30_gram219_run : box30328_30_gram218_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_30_gram219_run0 :=
  box30328_30_gram219_run0_eq

private def box30328_30_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram219_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram219_left : Option (Grid 12) := box30328_30_gram219_leftRows.map Grid.ofRows
private theorem box30328_30_gram219_left_eq : splitChild? row30328Orientation.signs box30328_30_gram219_run0 0 0 0 5 (108467895340888) false = box30328_30_gram219_left := by decide +kernel

private def box30328_30_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram219_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram219_right : Option (Grid 12) := box30328_30_gram219_rightRows.map Grid.ofRows
private theorem box30328_30_gram219_right_eq : splitChild? row30328Orientation.signs box30328_30_gram219_run0 0 0 0 5 (108467895340888) true = box30328_30_gram219_right := by decide +kernel

private def box30328_30_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram219_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_30_gram220_run0 : Option (Grid 12) := box30328_30_gram220_run0Rows.map Grid.ofRows
private theorem box30328_30_gram220_run0_eq : (box30328_30_gram219_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_30_gram220_run0 := by decide +kernel

private theorem box30328_30_gram220_run : box30328_30_gram219_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_30_gram220_run0 :=
  box30328_30_gram220_run0_eq

private def box30328_30_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram220_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram220_left : Option (Grid 12) := box30328_30_gram220_leftRows.map Grid.ofRows
private theorem box30328_30_gram220_left_eq : splitChild? row30328Orientation.signs box30328_30_gram220_run0 0 0 0 7 (130922616308685) false = box30328_30_gram220_left := by decide +kernel

private def box30328_30_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram220_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram220_right : Option (Grid 12) := box30328_30_gram220_rightRows.map Grid.ofRows
private theorem box30328_30_gram220_right_eq : splitChild? row30328Orientation.signs box30328_30_gram220_run0 0 0 0 7 (130922616308685) true = box30328_30_gram220_right := by decide +kernel

private def box30328_30_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram220_left.bind (run row30328Orientation.signs 24 0x7350753053b7b37553705320321053b731b7b3a5b1a5a372327053203120721053a771a5a175a372a17272a032707120))).map Grid.toRows)
private def box30328_30_gram221_run0 : Option (Grid 12) := box30328_30_gram221_run0Rows.map Grid.ofRows
private theorem box30328_30_gram221_run0_eq : (box30328_30_gram220_left.bind (run row30328Orientation.signs 24 0x7350753053b7b37553705320321053b731b7b3a5b1a5a372327053203120721053a771a5a175a372a17272a032707120)) = box30328_30_gram221_run0 := by decide +kernel

private theorem box30328_30_gram221_run : box30328_30_gram220_left.bind (run row30328Orientation.signs 24 0x7350753053b7b37553705320321053b731b7b3a5b1a5a372327053203120721053a771a5a175a372a17272a032707120) = box30328_30_gram221_run0 :=
  box30328_30_gram221_run0_eq

def box30328_30_gram221 : Tree 12 := .close 24 0x7350753053b7b37553705320321053b731b7b3a5b1a5a372327053203120721053a771a5a175a372a17272a032707120
private theorem box30328_30_gram221_checked : box30328_30_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram220_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram221_run (by decide +kernel)

private def box30328_30_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram220_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3758653637272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a0865053207120312053a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_30_gram222_run0 : Option (Grid 12) := box30328_30_gram222_run0Rows.map Grid.ofRows
private theorem box30328_30_gram222_run0_eq : (box30328_30_gram220_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3758653637272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a0865053207120312053a7a07380736572a372a072607232707230)) = box30328_30_gram222_run0 := by decide +kernel

private def box30328_30_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram222_run0.bind (run row30328Orientation.signs 2 0x76323210))).map Grid.toRows)
private def box30328_30_gram222_run32 : Option (Grid 12) := box30328_30_gram222_run32Rows.map Grid.ofRows
private theorem box30328_30_gram222_run32_eq : (box30328_30_gram222_run0.bind (run row30328Orientation.signs 2 0x76323210)) = box30328_30_gram222_run32 := by decide +kernel

private theorem box30328_30_gram222_run : box30328_30_gram220_right.bind (run row30328Orientation.signs 34 0x7632321063b8b3758653637272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a0865053207120312053a7a07380736572a372a072607232707230) = box30328_30_gram222_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x7632321063b8b3758653637272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a0865053207120312053a7a07380736572a372a072607232707230 box30328_30_gram222_run0_eq (box30328_30_gram222_run32_eq)

def box30328_30_gram222 : Tree 12 := .close 34 0x7632321063b8b3758653637272a031505320321063b853b731b7b3a5b1a571a5a175a372a172a07272a0865053207120312053a7a07380736572a372a072607232707230
private theorem box30328_30_gram222_checked : box30328_30_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram220_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram222_run (by decide +kernel)

def box30328_30_gram220 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (130922616308685) box30328_30_gram221 box30328_30_gram222
private theorem box30328_30_gram220_checked : box30328_30_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram220_run box30328_30_gram220_left_eq box30328_30_gram220_right_eq box30328_30_gram221_checked box30328_30_gram222_checked

private def box30328_30_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram219_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_30_gram223_run0 : Option (Grid 12) := box30328_30_gram223_run0Rows.map Grid.ofRows
private theorem box30328_30_gram223_run0_eq : (box30328_30_gram219_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_30_gram223_run0 := by decide +kernel

private theorem box30328_30_gram223_run : box30328_30_gram219_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_30_gram223_run0 :=
  box30328_30_gram223_run0_eq

private def box30328_30_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram223_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram223_left : Option (Grid 12) := box30328_30_gram223_leftRows.map Grid.ofRows
private theorem box30328_30_gram223_left_eq : splitChild? row30328Orientation.signs box30328_30_gram223_run0 0 0 0 7 (130922616308685) false = box30328_30_gram223_left := by decide +kernel

private def box30328_30_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram223_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram223_right : Option (Grid 12) := box30328_30_gram223_rightRows.map Grid.ofRows
private theorem box30328_30_gram223_right_eq : splitChild? row30328Orientation.signs box30328_30_gram223_run0 0 0 0 7 (130922616308685) true = box30328_30_gram223_right := by decide +kernel

private def box30328_30_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram223_left.bind (run row30328Orientation.signs 32 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a3725320321053b731b7b052b3a072a0b210b073a372a0726072b052b271b3a072a032a0b1a571a5a175a372a072b052b27172a03270b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_30_gram224_run0 : Option (Grid 12) := box30328_30_gram224_run0Rows.map Grid.ofRows
private theorem box30328_30_gram224_run0_eq : (box30328_30_gram223_left.bind (run row30328Orientation.signs 32 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a3725320321053b731b7b052b3a072a0b210b073a372a0726072b052b271b3a072a032a0b1a571a5a175a372a072b052b27172a03270b0a771a5a172a07272a07120)) = box30328_30_gram224_run0 := by decide +kernel

private def box30328_30_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram224_run0.bind (run row30328Orientation.signs 32 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a372))).map Grid.toRows)
private def box30328_30_gram224_run32 : Option (Grid 12) := box30328_30_gram224_run32Rows.map Grid.ofRows
private theorem box30328_30_gram224_run32_eq : (box30328_30_gram224_run0.bind (run row30328Orientation.signs 32 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a372)) = box30328_30_gram224_run32 := by decide +kernel

private def box30328_30_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram224_run32.bind (run row30328Orientation.signs 1 0x5320))).map Grid.toRows)
private def box30328_30_gram224_run64 : Option (Grid 12) := box30328_30_gram224_run64Rows.map Grid.ofRows
private theorem box30328_30_gram224_run64_eq : (box30328_30_gram224_run32.bind (run row30328Orientation.signs 1 0x5320)) = box30328_30_gram224_run64 := by decide +kernel

private theorem box30328_30_gram224_run : box30328_30_gram223_left.bind (run row30328Orientation.signs 65 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a3725320321053b731b7b052b3a072a0b210b073a372a0726072b052b271b3a072a032a0b1a571a5a175a372a072b052b27172a03270b0a771a5a172a07272a07120) = box30328_30_gram224_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a3725320321053b731b7b052b3a072a0b210b073a372a0726072b052b271b3a072a032a0b1a571a5a175a372a072b052b27172a03270b0a771a5a172a07272a07120 box30328_30_gram224_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a372 box30328_30_gram224_run32_eq (box30328_30_gram224_run64_eq))

def box30328_30_gram224 : Tree 12 := .close 65 0x532032a77286827676b58765658387538253a372637286b065b072a0865053203210b073a25380536572a372607265b0315082305320321053b731b7b3a5b073a3725320321053b731b7b052b3a072a0b210b073a372a0726072b052b271b3a072a032a0b1a571a5a175a372a072b052b27172a03270b0a771a5a172a07272a07120
private theorem box30328_30_gram224_checked : box30328_30_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram224_run (by decide +kernel)

private def box30328_30_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram223_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b031505320321063b853b731b7b073b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7b2a6a0738073a07232707230))).map Grid.toRows)
private def box30328_30_gram225_run0 : Option (Grid 12) := box30328_30_gram225_run0Rows.map Grid.ofRows
private theorem box30328_30_gram225_run0_eq : (box30328_30_gram223_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b031505320321063b853b731b7b073b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7b2a6a0738073a07232707230)) = box30328_30_gram225_run0 := by decide +kernel

private def box30328_30_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram225_run0.bind (run row30328Orientation.signs 3 0x7632321063b8))).map Grid.toRows)
private def box30328_30_gram225_run32 : Option (Grid 12) := box30328_30_gram225_run32Rows.map Grid.ofRows
private theorem box30328_30_gram225_run32_eq : (box30328_30_gram225_run0.bind (run row30328Orientation.signs 3 0x7632321063b8)) = box30328_30_gram225_run32 := by decide +kernel

private theorem box30328_30_gram225_run : box30328_30_gram223_right.bind (run row30328Orientation.signs 35 0x7632321063b88653637265b031505320321063b853b731b7b073b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7b2a6a0738073a07232707230) = box30328_30_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7632321063b88653637265b031505320321063b853b731b7b073b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7b2a6a0738073a07232707230 box30328_30_gram225_run0_eq (box30328_30_gram225_run32_eq)

def box30328_30_gram225 : Tree 12 := .close 35 0x7632321063b88653637265b031505320321063b853b731b7b073b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7b2a6a0738073a07232707230
private theorem box30328_30_gram225_checked : box30328_30_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram223_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram225_run (by decide +kernel)

def box30328_30_gram223 : Tree 12 := .split 2 0x31202150 0 7 (130922616308685) box30328_30_gram224 box30328_30_gram225
private theorem box30328_30_gram223_checked : box30328_30_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram223_run box30328_30_gram223_left_eq box30328_30_gram223_right_eq box30328_30_gram224_checked box30328_30_gram225_checked

def box30328_30_gram219 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (108467895340888) box30328_30_gram220 box30328_30_gram223
private theorem box30328_30_gram219_checked : box30328_30_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram219_run box30328_30_gram219_left_eq box30328_30_gram219_right_eq box30328_30_gram220_checked box30328_30_gram223_checked

private def box30328_30_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram218_right.bind (run row30328Orientation.signs 7 0x71a565a7b3a753a787b5a1b5ba75))).map Grid.toRows)
private def box30328_30_gram226_run0 : Option (Grid 12) := box30328_30_gram226_run0Rows.map Grid.ofRows
private theorem box30328_30_gram226_run0_eq : (box30328_30_gram218_right.bind (run row30328Orientation.signs 7 0x71a565a7b3a753a787b5a1b5ba75)) = box30328_30_gram226_run0 := by decide +kernel

private theorem box30328_30_gram226_run : box30328_30_gram218_right.bind (run row30328Orientation.signs 7 0x71a565a7b3a753a787b5a1b5ba75) = box30328_30_gram226_run0 :=
  box30328_30_gram226_run0_eq

private def box30328_30_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram226_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram226_left : Option (Grid 12) := box30328_30_gram226_leftRows.map Grid.ofRows
private theorem box30328_30_gram226_left_eq : splitChild? row30328Orientation.signs box30328_30_gram226_run0 0 0 0 5 (108467895340888) false = box30328_30_gram226_left := by decide +kernel

private def box30328_30_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram226_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram226_right : Option (Grid 12) := box30328_30_gram226_rightRows.map Grid.ofRows
private theorem box30328_30_gram226_right_eq : splitChild? row30328Orientation.signs box30328_30_gram226_run0 0 0 0 5 (108467895340888) true = box30328_30_gram226_right := by decide +kernel

private def box30328_30_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram226_left.bind (run row30328Orientation.signs 31 0xb087b075b073807387537053b35253705320321053b731b7b2a6b3a5b1a5a175a37232505320712053b7b3a5a3723270721071a5a1b77120312021505320))).map Grid.toRows)
private def box30328_30_gram227_run0 : Option (Grid 12) := box30328_30_gram227_run0Rows.map Grid.ofRows
private theorem box30328_30_gram227_run0_eq : (box30328_30_gram226_left.bind (run row30328Orientation.signs 31 0xb087b075b073807387537053b35253705320321053b731b7b2a6b3a5b1a5a175a37232505320712053b7b3a5a3723270721071a5a1b77120312021505320)) = box30328_30_gram227_run0 := by decide +kernel

private theorem box30328_30_gram227_run : box30328_30_gram226_left.bind (run row30328Orientation.signs 31 0xb087b075b073807387537053b35253705320321053b731b7b2a6b3a5b1a5a175a37232505320712053b7b3a5a3723270721071a5a1b77120312021505320) = box30328_30_gram227_run0 :=
  box30328_30_gram227_run0_eq

def box30328_30_gram227 : Tree 12 := .close 31 0xb087b075b073807387537053b35253705320321053b731b7b2a6b3a5b1a5a175a37232505320712053b7b3a5a3723270721071a5a1b77120312021505320
private theorem box30328_30_gram227_checked : box30328_30_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram227_run (by decide +kernel)

private def box30328_30_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram226_right.bind (run row30328Orientation.signs 9 0x71a5a175a1b7b1a571a5a1b7712031202150))).map Grid.toRows)
private def box30328_30_gram228_run0 : Option (Grid 12) := box30328_30_gram228_run0Rows.map Grid.ofRows
private theorem box30328_30_gram228_run0_eq : (box30328_30_gram226_right.bind (run row30328Orientation.signs 9 0x71a5a175a1b7b1a571a5a1b7712031202150)) = box30328_30_gram228_run0 := by decide +kernel

private theorem box30328_30_gram228_run : box30328_30_gram226_right.bind (run row30328Orientation.signs 9 0x71a5a175a1b7b1a571a5a1b7712031202150) = box30328_30_gram228_run0 :=
  box30328_30_gram228_run0_eq

private def box30328_30_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram228_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram228_left : Option (Grid 12) := box30328_30_gram228_leftRows.map Grid.ofRows
private theorem box30328_30_gram228_left_eq : splitChild? row30328Orientation.signs box30328_30_gram228_run0 0 0 0 7 (130922616308685) false = box30328_30_gram228_left := by decide +kernel

private def box30328_30_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram228_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram228_right : Option (Grid 12) := box30328_30_gram228_rightRows.map Grid.ofRows
private theorem box30328_30_gram228_right_eq : splitChild? row30328Orientation.signs box30328_30_gram228_run0 0 0 0 7 (130922616308685) true = box30328_30_gram228_right := by decide +kernel

private def box30328_30_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram228_left.bind (run row30328Orientation.signs 8 0x70525071752121707250715071207210))).map Grid.toRows)
private def box30328_30_gram229_run0 : Option (Grid 12) := box30328_30_gram229_run0Rows.map Grid.ofRows
private theorem box30328_30_gram229_run0_eq : (box30328_30_gram228_left.bind (run row30328Orientation.signs 8 0x70525071752121707250715071207210)) = box30328_30_gram229_run0 := by decide +kernel

private theorem box30328_30_gram229_run : box30328_30_gram228_left.bind (run row30328Orientation.signs 8 0x70525071752121707250715071207210) = box30328_30_gram229_run0 :=
  box30328_30_gram229_run0_eq

def box30328_30_gram229 : Tree 12 := .close 8 0x70525071752121707250715071207210
private theorem box30328_30_gram229_checked : box30328_30_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram229_run (by decide +kernel)

private def box30328_30_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram228_right.bind (run row30328Orientation.signs 29 0x856363727632653272a053705320321063b853b731b7b3a5b1a5a175a372a072725172a08650715053207120a07380736572a072607232707230))).map Grid.toRows)
private def box30328_30_gram230_run0 : Option (Grid 12) := box30328_30_gram230_run0Rows.map Grid.ofRows
private theorem box30328_30_gram230_run0_eq : (box30328_30_gram228_right.bind (run row30328Orientation.signs 29 0x856363727632653272a053705320321063b853b731b7b3a5b1a5a175a372a072725172a08650715053207120a07380736572a072607232707230)) = box30328_30_gram230_run0 := by decide +kernel

private theorem box30328_30_gram230_run : box30328_30_gram228_right.bind (run row30328Orientation.signs 29 0x856363727632653272a053705320321063b853b731b7b3a5b1a5a175a372a072725172a08650715053207120a07380736572a072607232707230) = box30328_30_gram230_run0 :=
  box30328_30_gram230_run0_eq

def box30328_30_gram230 : Tree 12 := .close 29 0x856363727632653272a053705320321063b853b731b7b3a5b1a5a175a372a072725172a08650715053207120a07380736572a072607232707230
private theorem box30328_30_gram230_checked : box30328_30_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram230_run (by decide +kernel)

def box30328_30_gram228 : Tree 12 := .split 9 0x71a5a175a1b7b1a571a5a1b7712031202150 0 7 (130922616308685) box30328_30_gram229 box30328_30_gram230
private theorem box30328_30_gram228_checked : box30328_30_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram228_run box30328_30_gram228_left_eq box30328_30_gram228_right_eq box30328_30_gram229_checked box30328_30_gram230_checked

def box30328_30_gram226 : Tree 12 := .split 7 0x71a565a7b3a753a787b5a1b5ba75 0 5 (108467895340888) box30328_30_gram227 box30328_30_gram228
private theorem box30328_30_gram226_checked : box30328_30_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram218_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram226_run box30328_30_gram226_left_eq box30328_30_gram226_right_eq box30328_30_gram227_checked box30328_30_gram228_checked

def box30328_30_gram218 : Tree 12 := .split 3 0xa372a0723270 5 7 (-150019060492472) box30328_30_gram219 box30328_30_gram226
private theorem box30328_30_gram218_checked : box30328_30_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram218_run box30328_30_gram218_left_eq box30328_30_gram218_right_eq box30328_30_gram219_checked box30328_30_gram226_checked

private def box30328_30_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram217_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230))).map Grid.toRows)
private def box30328_30_gram231_run0 : Option (Grid 12) := box30328_30_gram231_run0Rows.map Grid.ofRows
private theorem box30328_30_gram231_run0_eq : (box30328_30_gram217_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230)) = box30328_30_gram231_run0 := by decide +kernel

private theorem box30328_30_gram231_run : box30328_30_gram217_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230) = box30328_30_gram231_run0 :=
  box30328_30_gram231_run0_eq

private def box30328_30_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram231_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram231_left : Option (Grid 12) := box30328_30_gram231_leftRows.map Grid.ofRows
private theorem box30328_30_gram231_left_eq : splitChild? row30328Orientation.signs box30328_30_gram231_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram231_left := by decide +kernel

private def box30328_30_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram231_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram231_right : Option (Grid 12) := box30328_30_gram231_rightRows.map Grid.ofRows
private theorem box30328_30_gram231_right_eq : splitChild? row30328Orientation.signs box30328_30_gram231_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram231_right := by decide +kernel

private def box30328_30_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram231_left.bind (run row30328Orientation.signs 23 0x763063b8b38786758730652080b6b07360738653805363b853b7b3a08650b073b3a2b0526052b2a7b2a6ba756572))).map Grid.toRows)
private def box30328_30_gram232_run0 : Option (Grid 12) := box30328_30_gram232_run0Rows.map Grid.ofRows
private theorem box30328_30_gram232_run0_eq : (box30328_30_gram231_left.bind (run row30328Orientation.signs 23 0x763063b8b38786758730652080b6b07360738653805363b853b7b3a08650b073b3a2b0526052b2a7b2a6ba756572)) = box30328_30_gram232_run0 := by decide +kernel

private theorem box30328_30_gram232_run : box30328_30_gram231_left.bind (run row30328Orientation.signs 23 0x763063b8b38786758730652080b6b07360738653805363b853b7b3a08650b073b3a2b0526052b2a7b2a6ba756572) = box30328_30_gram232_run0 :=
  box30328_30_gram232_run0_eq

def box30328_30_gram232 : Tree 12 := .close 23 0x763063b8b38786758730652080b6b07360738653805363b853b7b3a08650b073b3a2b0526052b2a7b2a6ba756572
private theorem box30328_30_gram232_checked : box30328_30_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram231_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram232_run (by decide +kernel)

private def box30328_30_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram231_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_30_gram233_run0 : Option (Grid 12) := box30328_30_gram233_run0Rows.map Grid.ofRows
private theorem box30328_30_gram233_run0_eq : (box30328_30_gram231_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75)) = box30328_30_gram233_run0 := by decide +kernel

private theorem box30328_30_gram233_run : box30328_30_gram231_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75) = box30328_30_gram233_run0 :=
  box30328_30_gram233_run0_eq

def box30328_30_gram233 : Tree 12 := .close 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75
private theorem box30328_30_gram233_checked : box30328_30_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram233_run (by decide +kernel)

def box30328_30_gram231 : Tree 12 := .split 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230 5 7 (-150019060492472) box30328_30_gram232 box30328_30_gram233
private theorem box30328_30_gram231_checked : box30328_30_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram217_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram231_run box30328_30_gram231_left_eq box30328_30_gram231_right_eq box30328_30_gram232_checked box30328_30_gram233_checked

def box30328_30_gram217 : Tree 12 := .split 0 0x0 0 7 (142149976792583) box30328_30_gram218 box30328_30_gram231
private theorem box30328_30_gram217_checked : box30328_30_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram217_run box30328_30_gram217_left_eq box30328_30_gram217_right_eq box30328_30_gram218_checked box30328_30_gram231_checked

def box30328_30_gram203 : Tree 12 := .split 2 0x65a7ba75 0 5 (97240534856990) box30328_30_gram204 box30328_30_gram217
theorem box30328_30_gram203_checked : box30328_30_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram203_run box30328_30_gram203_left_eq box30328_30_gram203_right_eq box30328_30_gram204_checked box30328_30_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

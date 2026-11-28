module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_3_gram207_run : box30328_3_gram193_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram193_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram193_right

private def box30328_3_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram193_right 0 0 0 5 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram207_left : Option (Grid 12) := box30328_3_gram207_leftRows.map Grid.ofRows
private theorem box30328_3_gram207_left_eq : splitChild? row30328Orientation.signs box30328_3_gram193_right 0 0 0 5 (133535555458154) false = box30328_3_gram207_left := by decide +kernel

private def box30328_3_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram193_right 0 0 0 5 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram207_right : Option (Grid 12) := box30328_3_gram207_rightRows.map Grid.ofRows
private theorem box30328_3_gram207_right_eq : splitChild? row30328Orientation.signs box30328_3_gram193_right 0 0 0 5 (133535555458154) true = box30328_3_gram207_right := by decide +kernel

private def box30328_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram207_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_3_gram208_run0 : Option (Grid 12) := box30328_3_gram208_run0Rows.map Grid.ofRows
private theorem box30328_3_gram208_run0_eq : (box30328_3_gram207_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_3_gram208_run0 := by decide +kernel

private theorem box30328_3_gram208_run : box30328_3_gram207_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_3_gram208_run0 :=
  box30328_3_gram208_run0_eq

private def box30328_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram208_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram208_left : Option (Grid 12) := box30328_3_gram208_leftRows.map Grid.ofRows
private theorem box30328_3_gram208_left_eq : splitChild? row30328Orientation.signs box30328_3_gram208_run0 0 0 0 7 (133535555458154) false = box30328_3_gram208_left := by decide +kernel

private def box30328_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram208_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram208_right : Option (Grid 12) := box30328_3_gram208_rightRows.map Grid.ofRows
private theorem box30328_3_gram208_right_eq : splitChild? row30328Orientation.signs box30328_3_gram208_run0 0 0 0 7 (133535555458154) true = box30328_3_gram208_right := by decide +kernel

private def box30328_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram208_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_3_gram209_run0 : Option (Grid 12) := box30328_3_gram209_run0Rows.map Grid.ofRows
private theorem box30328_3_gram209_run0_eq : (box30328_3_gram208_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072)) = box30328_3_gram209_run0 := by decide +kernel

private theorem box30328_3_gram209_run : box30328_3_gram208_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072) = box30328_3_gram209_run0 :=
  box30328_3_gram209_run0_eq

private def box30328_3_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram209_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram209_left : Option (Grid 12) := box30328_3_gram209_leftRows.map Grid.ofRows
private theorem box30328_3_gram209_left_eq : splitChild? row30328Orientation.signs box30328_3_gram209_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram209_left := by decide +kernel

private def box30328_3_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram209_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram209_right : Option (Grid 12) := box30328_3_gram209_rightRows.map Grid.ofRows
private theorem box30328_3_gram209_right_eq : splitChild? row30328Orientation.signs box30328_3_gram209_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram209_right := by decide +kernel

private def box30328_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram209_left.bind (run row30328Orientation.signs 19 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_3_gram210_run0 : Option (Grid 12) := box30328_3_gram210_run0Rows.map Grid.ofRows
private theorem box30328_3_gram210_run0_eq : (box30328_3_gram209_left.bind (run row30328Orientation.signs 19 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0)) = box30328_3_gram210_run0 := by decide +kernel

private theorem box30328_3_gram210_run : box30328_3_gram209_left.bind (run row30328Orientation.signs 19 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0) = box30328_3_gram210_run0 :=
  box30328_3_gram210_run0_eq

private def box30328_3_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram210_run0 0 0 0 5 (121703688875783) false).map Grid.toRows)
private def box30328_3_gram210_left : Option (Grid 12) := box30328_3_gram210_leftRows.map Grid.ofRows
private theorem box30328_3_gram210_left_eq : splitChild? row30328Orientation.signs box30328_3_gram210_run0 0 0 0 5 (121703688875783) false = box30328_3_gram210_left := by decide +kernel

private def box30328_3_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram210_run0 0 0 0 5 (121703688875783) true).map Grid.toRows)
private def box30328_3_gram210_right : Option (Grid 12) := box30328_3_gram210_rightRows.map Grid.ofRows
private theorem box30328_3_gram210_right_eq : splitChild? row30328Orientation.signs box30328_3_gram210_run0 0 0 0 5 (121703688875783) true = box30328_3_gram210_right := by decide +kernel

private def box30328_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram210_left.bind (run row30328Orientation.signs 30 0x65838653637265b05310321063b853b772b5b07386503150b310531053b7b073b3a26572a37231726072b052b2713270721071a5a172712031202150))).map Grid.toRows)
private def box30328_3_gram211_run0 : Option (Grid 12) := box30328_3_gram211_run0Rows.map Grid.ofRows
private theorem box30328_3_gram211_run0_eq : (box30328_3_gram210_left.bind (run row30328Orientation.signs 30 0x65838653637265b05310321063b853b772b5b07386503150b310531053b7b073b3a26572a37231726072b052b2713270721071a5a172712031202150)) = box30328_3_gram211_run0 := by decide +kernel

private theorem box30328_3_gram211_run : box30328_3_gram210_left.bind (run row30328Orientation.signs 30 0x65838653637265b05310321063b853b772b5b07386503150b310531053b7b073b3a26572a37231726072b052b2713270721071a5a172712031202150) = box30328_3_gram211_run0 :=
  box30328_3_gram211_run0_eq

def box30328_3_gram211 : Tree 12 := .close 30 0x65838653637265b05310321063b853b772b5b07386503150b310531053b7b073b3a26572a37231726072b052b2713270721071a5a172712031202150
private theorem box30328_3_gram211_checked : box30328_3_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram211_run (by decide +kernel)

private def box30328_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram210_right.bind (run row30328Orientation.signs 32 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210321071a5b073a372a1723172a072b052b271a051b3a0721071a5b073b3a2a372a172b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150))).map Grid.toRows)
private def box30328_3_gram212_run0 : Option (Grid 12) := box30328_3_gram212_run0Rows.map Grid.ofRows
private theorem box30328_3_gram212_run0_eq : (box30328_3_gram210_right.bind (run row30328Orientation.signs 32 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210321071a5b073a372a1723172a072b052b271a051b3a0721071a5b073b3a2a372a172b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150)) = box30328_3_gram212_run0 := by decide +kernel

private def box30328_3_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram212_run0.bind (run row30328Orientation.signs 32 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210))).map Grid.toRows)
private def box30328_3_gram212_run32 : Option (Grid 12) := box30328_3_gram212_run32Rows.map Grid.ofRows
private theorem box30328_3_gram212_run32_eq : (box30328_3_gram212_run0.bind (run row30328Orientation.signs 32 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210)) = box30328_3_gram212_run32 := by decide +kernel

private theorem box30328_3_gram212_run : box30328_3_gram210_right.bind (run row30328Orientation.signs 64 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210321071a5b073a372a1723172a072b052b271a051b3a0721071a5b073b3a2a372a172b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150) = box30328_3_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210321071a5b073a372a1723172a072b052b271a051b3a0721071a5b073b3a2a372a172b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150 box30328_3_gram212_run0_eq (box30328_3_gram212_run32_eq)

def box30328_3_gram212 : Tree 12 := .close 64 0x658385736372876286b065b072a0865053203210a2538253805365b2a372a0726072a051b250315082305310321053b772b5b073a1723172b052b3a0b2107210321071a5b073a372a1723172a072b052b271a051b3a0721071a5b073b3a2a372a172b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150
private theorem box30328_3_gram212_checked : box30328_3_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram212_run (by decide +kernel)

def box30328_3_gram210 : Tree 12 := .split 19 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0 0 5 (121703688875783) box30328_3_gram211 box30328_3_gram212
private theorem box30328_3_gram210_checked : box30328_3_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram209_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram210_run box30328_3_gram210_left_eq box30328_3_gram210_right_eq box30328_3_gram211_checked box30328_3_gram212_checked

private def box30328_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram209_right.bind (run row30328Orientation.signs 28 0x8530531053b731b750b780b671a58675b075b07365726072b052b3a072a0a370b210a0b7b0a772b5b052a051b210a1b765a7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_3_gram213_run0 : Option (Grid 12) := box30328_3_gram213_run0Rows.map Grid.ofRows
private theorem box30328_3_gram213_run0_eq : (box30328_3_gram209_right.bind (run row30328Orientation.signs 28 0x8530531053b731b750b780b671a58675b075b07365726072b052b3a072a0a370b210a0b7b0a772b5b052a051b210a1b765a7b3a7b0a7ba75)) = box30328_3_gram213_run0 := by decide +kernel

private theorem box30328_3_gram213_run : box30328_3_gram209_right.bind (run row30328Orientation.signs 28 0x8530531053b731b750b780b671a58675b075b07365726072b052b3a072a0a370b210a0b7b0a772b5b052a051b210a1b765a7b3a7b0a7ba75) = box30328_3_gram213_run0 :=
  box30328_3_gram213_run0_eq

def box30328_3_gram213 : Tree 12 := .close 28 0x8530531053b731b750b780b671a58675b075b07365726072b052b3a072a0a370b210a0b7b0a772b5b052a051b210a1b765a7b3a7b0a7ba75
private theorem box30328_3_gram213_checked : box30328_3_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram213_run (by decide +kernel)

def box30328_3_gram209 : Tree 12 := .split 10 0xa07272a0a07272a07120a07272a0a07272a0a072 5 7 (-135729048382044) box30328_3_gram210 box30328_3_gram213
private theorem box30328_3_gram209_checked : box30328_3_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram209_run box30328_3_gram209_left_eq box30328_3_gram209_right_eq box30328_3_gram210_checked box30328_3_gram213_checked

private def box30328_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram208_right.bind (run row30328Orientation.signs 32 0x53a7b376b07332a063b8b3766572a3726372a072607272a032a0865063b8b3766572a3726372a072607272a0a07272a0a07272a032708650a1206572a072607272a0a07272a0a07272a07120a07380737230))).map Grid.toRows)
private def box30328_3_gram214_run0 : Option (Grid 12) := box30328_3_gram214_run0Rows.map Grid.ofRows
private theorem box30328_3_gram214_run0_eq : (box30328_3_gram208_right.bind (run row30328Orientation.signs 32 0x53a7b376b07332a063b8b3766572a3726372a072607272a032a0865063b8b3766572a3726372a072607272a0a07272a0a07272a032708650a1206572a072607272a0a07272a0a07272a07120a07380737230)) = box30328_3_gram214_run0 := by decide +kernel

private def box30328_3_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram214_run0.bind (run row30328Orientation.signs 9 0x53a7b376b07332a063b8b3766572a3726372))).map Grid.toRows)
private def box30328_3_gram214_run32 : Option (Grid 12) := box30328_3_gram214_run32Rows.map Grid.ofRows
private theorem box30328_3_gram214_run32_eq : (box30328_3_gram214_run0.bind (run row30328Orientation.signs 9 0x53a7b376b07332a063b8b3766572a3726372)) = box30328_3_gram214_run32 := by decide +kernel

private theorem box30328_3_gram214_run : box30328_3_gram208_right.bind (run row30328Orientation.signs 41 0x53a7b376b07332a063b8b3766572a3726372a072607272a032a0865063b8b3766572a3726372a072607272a0a07272a0a07272a032708650a1206572a072607272a0a07272a0a07272a07120a07380737230) = box30328_3_gram214_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x53a7b376b07332a063b8b3766572a3726372a072607272a032a0865063b8b3766572a3726372a072607272a0a07272a0a07272a032708650a1206572a072607272a0a07272a0a07272a07120a07380737230 box30328_3_gram214_run0_eq (box30328_3_gram214_run32_eq)

private def box30328_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram214_run32 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram214_left : Option (Grid 12) := box30328_3_gram214_leftRows.map Grid.ofRows
private theorem box30328_3_gram214_left_eq : splitChild? row30328Orientation.signs box30328_3_gram214_run32 0 0 5 7 (-135729048382044) false = box30328_3_gram214_left := by decide +kernel

private def box30328_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram214_run32 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram214_right : Option (Grid 12) := box30328_3_gram214_rightRows.map Grid.ofRows
private theorem box30328_3_gram214_right_eq : splitChild? row30328Orientation.signs box30328_3_gram214_run32 0 0 5 7 (-135729048382044) true = box30328_3_gram214_right := by decide +kernel

private def box30328_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram214_left.bind (run row30328Orientation.signs 32 0x7063637260727260763063b860738653b3a0637086506520532063b853b7b0736073b052b3a0b2a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a086505320b210))).map Grid.toRows)
private def box30328_3_gram215_run0 : Option (Grid 12) := box30328_3_gram215_run0Rows.map Grid.ofRows
private theorem box30328_3_gram215_run0_eq : (box30328_3_gram214_left.bind (run row30328Orientation.signs 32 0x7063637260727260763063b860738653b3a0637086506520532063b853b7b0736073b052b3a0b2a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a086505320b210)) = box30328_3_gram215_run0 := by decide +kernel

private def box30328_3_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram215_run0.bind (run row30328Orientation.signs 4 0x7063637260727260))).map Grid.toRows)
private def box30328_3_gram215_run32 : Option (Grid 12) := box30328_3_gram215_run32Rows.map Grid.ofRows
private theorem box30328_3_gram215_run32_eq : (box30328_3_gram215_run0.bind (run row30328Orientation.signs 4 0x7063637260727260)) = box30328_3_gram215_run32 := by decide +kernel

private theorem box30328_3_gram215_run : box30328_3_gram214_left.bind (run row30328Orientation.signs 36 0x7063637260727260763063b860738653b3a0637086506520532063b853b7b0736073b052b3a0b2a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a086505320b210) = box30328_3_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7063637260727260763063b860738653b3a0637086506520532063b853b7b0736073b052b3a0b2a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a086505320b210 box30328_3_gram215_run0_eq (box30328_3_gram215_run32_eq)

def box30328_3_gram215 : Tree 12 := .close 36 0x7063637260727260763063b860738653b3a0637086506520532063b853b7b0736073b052b3a0b2a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a086505320b210
private theorem box30328_3_gram215_checked : box30328_3_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram215_run (by decide +kernel)

private def box30328_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram214_right.bind (run row30328Orientation.signs 21 0x60b880b6b073607386538053b05286505310b21063b853b731b765a7b3a7b0a7b3a571a5ba75a1725320))).map Grid.toRows)
private def box30328_3_gram216_run0 : Option (Grid 12) := box30328_3_gram216_run0Rows.map Grid.ofRows
private theorem box30328_3_gram216_run0_eq : (box30328_3_gram214_right.bind (run row30328Orientation.signs 21 0x60b880b6b073607386538053b05286505310b21063b853b731b765a7b3a7b0a7b3a571a5ba75a1725320)) = box30328_3_gram216_run0 := by decide +kernel

private theorem box30328_3_gram216_run : box30328_3_gram214_right.bind (run row30328Orientation.signs 21 0x60b880b6b073607386538053b05286505310b21063b853b731b765a7b3a7b0a7b3a571a5ba75a1725320) = box30328_3_gram216_run0 :=
  box30328_3_gram216_run0_eq

def box30328_3_gram216 : Tree 12 := .close 21 0x60b880b6b073607386538053b05286505310b21063b853b731b765a7b3a7b0a7b3a571a5ba75a1725320
private theorem box30328_3_gram216_checked : box30328_3_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram216_run (by decide +kernel)

def box30328_3_gram214 : Tree 12 := .split 41 0x53a7b376b07332a063b8b3766572a3726372a072607272a032a0865063b8b3766572a3726372a072607272a0a07272a0a07272a032708650a1206572a072607272a0a07272a0a07272a07120a07380737230 5 7 (-135729048382044) box30328_3_gram215 box30328_3_gram216
private theorem box30328_3_gram214_checked : box30328_3_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram214_run box30328_3_gram214_left_eq box30328_3_gram214_right_eq box30328_3_gram215_checked box30328_3_gram216_checked

def box30328_3_gram208 : Tree 12 := .split 2 0x31202150 0 7 (133535555458154) box30328_3_gram209 box30328_3_gram214
private theorem box30328_3_gram208_checked : box30328_3_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram208_run box30328_3_gram208_left_eq box30328_3_gram208_right_eq box30328_3_gram209_checked box30328_3_gram214_checked

private def box30328_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram207_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_3_gram217_run0 : Option (Grid 12) := box30328_3_gram217_run0Rows.map Grid.ofRows
private theorem box30328_3_gram217_run0_eq : (box30328_3_gram207_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_3_gram217_run0 := by decide +kernel

private theorem box30328_3_gram217_run : box30328_3_gram207_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_3_gram217_run0 :=
  box30328_3_gram217_run0_eq

private def box30328_3_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram217_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram217_left : Option (Grid 12) := box30328_3_gram217_leftRows.map Grid.ofRows
private theorem box30328_3_gram217_left_eq : splitChild? row30328Orientation.signs box30328_3_gram217_run0 0 0 0 7 (133535555458154) false = box30328_3_gram217_left := by decide +kernel

private def box30328_3_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram217_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram217_right : Option (Grid 12) := box30328_3_gram217_rightRows.map Grid.ofRows
private theorem box30328_3_gram217_right_eq : splitChild? row30328Orientation.signs box30328_3_gram217_run0 0 0 0 7 (133535555458154) true = box30328_3_gram217_right := by decide +kernel

private def box30328_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram217_left.bind (run row30328Orientation.signs 9 0xa07272a06372a07272a032706120a07272a0))).map Grid.toRows)
private def box30328_3_gram218_run0 : Option (Grid 12) := box30328_3_gram218_run0Rows.map Grid.ofRows
private theorem box30328_3_gram218_run0_eq : (box30328_3_gram217_left.bind (run row30328Orientation.signs 9 0xa07272a06372a07272a032706120a07272a0)) = box30328_3_gram218_run0 := by decide +kernel

private theorem box30328_3_gram218_run : box30328_3_gram217_left.bind (run row30328Orientation.signs 9 0xa07272a06372a07272a032706120a07272a0) = box30328_3_gram218_run0 :=
  box30328_3_gram218_run0_eq

private def box30328_3_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram218_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram218_left : Option (Grid 12) := box30328_3_gram218_leftRows.map Grid.ofRows
private theorem box30328_3_gram218_left_eq : splitChild? row30328Orientation.signs box30328_3_gram218_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram218_left := by decide +kernel

private def box30328_3_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram218_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram218_right : Option (Grid 12) := box30328_3_gram218_rightRows.map Grid.ofRows
private theorem box30328_3_gram218_right_eq : splitChild? row30328Orientation.signs box30328_3_gram218_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram218_right := by decide +kernel

private def box30328_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram218_left.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b0523270b2a5b0a5ba7572a0))).map Grid.toRows)
private def box30328_3_gram219_run0 : Option (Grid 12) := box30328_3_gram219_run0Rows.map Grid.ofRows
private theorem box30328_3_gram219_run0_eq : (box30328_3_gram218_left.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b0523270b2a5b0a5ba7572a0)) = box30328_3_gram219_run0 := by decide +kernel

private def box30328_3_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram219_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_3_gram219_run32 : Option (Grid 12) := box30328_3_gram219_run32Rows.map Grid.ofRows
private theorem box30328_3_gram219_run32_eq : (box30328_3_gram219_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a0)) = box30328_3_gram219_run32 := by decide +kernel

private def box30328_3_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram219_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b5))).map Grid.toRows)
private def box30328_3_gram219_run64 : Option (Grid 12) := box30328_3_gram219_run64Rows.map Grid.ofRows
private theorem box30328_3_gram219_run64_eq : (box30328_3_gram219_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b5)) = box30328_3_gram219_run64 := by decide +kernel

private def box30328_3_gram219_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram219_run64.bind (run row30328Orientation.signs 15 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b7))).map Grid.toRows)
private def box30328_3_gram219_run96 : Option (Grid 12) := box30328_3_gram219_run96Rows.map Grid.ofRows
private theorem box30328_3_gram219_run96_eq : (box30328_3_gram219_run64.bind (run row30328Orientation.signs 15 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b7)) = box30328_3_gram219_run96 := by decide +kernel

private theorem box30328_3_gram219_run : box30328_3_gram218_left.bind (run row30328Orientation.signs 111 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b0523270b2a5b0a5ba7572a0) = box30328_3_gram219_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b0523270b2a5b0a5ba7572a0 box30328_3_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 47 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a0 box30328_3_gram219_run32_eq (run_from_eq row30328Orientation.signs 32 15 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b5 box30328_3_gram219_run64_eq (box30328_3_gram219_run96_eq)))

private def box30328_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram219_run96 0 0 0 5 (145367422040525) false).map Grid.toRows)
private def box30328_3_gram219_left : Option (Grid 12) := box30328_3_gram219_leftRows.map Grid.ofRows
private theorem box30328_3_gram219_left_eq : splitChild? row30328Orientation.signs box30328_3_gram219_run96 0 0 0 5 (145367422040525) false = box30328_3_gram219_left := by decide +kernel

private def box30328_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram219_run96 0 0 0 5 (145367422040525) true).map Grid.toRows)
private def box30328_3_gram219_right : Option (Grid 12) := box30328_3_gram219_rightRows.map Grid.ofRows
private theorem box30328_3_gram219_right_eq : splitChild? row30328Orientation.signs box30328_3_gram219_run96 0 0 0 5 (145367422040525) true = box30328_3_gram219_right := by decide +kernel

private def box30328_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram219_left.bind (run row30328Orientation.signs 17 0x8065658386738073637260728762653272a05320321063b882b68253a05186a02150))).map Grid.toRows)
private def box30328_3_gram220_run0 : Option (Grid 12) := box30328_3_gram220_run0Rows.map Grid.ofRows
private theorem box30328_3_gram220_run0_eq : (box30328_3_gram219_left.bind (run row30328Orientation.signs 17 0x8065658386738073637260728762653272a05320321063b882b68253a05186a02150)) = box30328_3_gram220_run0 := by decide +kernel

private theorem box30328_3_gram220_run : box30328_3_gram219_left.bind (run row30328Orientation.signs 17 0x8065658386738073637260728762653272a05320321063b882b68253a05186a02150) = box30328_3_gram220_run0 :=
  box30328_3_gram220_run0_eq

def box30328_3_gram220 : Tree 12 := .close 17 0x8065658386738073637260728762653272a05320321063b882b68253a05186a02150
private theorem box30328_3_gram220_checked : box30328_3_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram220_run (by decide +kernel)

private def box30328_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram219_right.bind (run row30328Orientation.signs 26 0x80b66085658380738653637287626532657172a032a063b882b6a0b58753a25382536172b052a05161b086a0b2a072a021505310))).map Grid.toRows)
private def box30328_3_gram221_run0 : Option (Grid 12) := box30328_3_gram221_run0Rows.map Grid.ofRows
private theorem box30328_3_gram221_run0_eq : (box30328_3_gram219_right.bind (run row30328Orientation.signs 26 0x80b66085658380738653637287626532657172a032a063b882b6a0b58753a25382536172b052a05161b086a0b2a072a021505310)) = box30328_3_gram221_run0 := by decide +kernel

private theorem box30328_3_gram221_run : box30328_3_gram219_right.bind (run row30328Orientation.signs 26 0x80b66085658380738653637287626532657172a032a063b882b6a0b58753a25382536172b052a05161b086a0b2a072a021505310) = box30328_3_gram221_run0 :=
  box30328_3_gram221_run0_eq

def box30328_3_gram221 : Tree 12 := .close 26 0x80b66085658380738653637287626532657172a032a063b882b6a0b58753a25382536172b052a05161b086a0b2a072a021505310
private theorem box30328_3_gram221_checked : box30328_3_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram221_run (by decide +kernel)

def box30328_3_gram219 : Tree 12 := .split 111 0xa3b7a0b58073a8538753a253a672b052a051a8b0b2a0b3708230a8b7a3b753b7a175b07380738753a172607272a0b3707130b3105310321053b7a0b5b073b3a03170713072b571a5a3723172b052a051a1b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b0523270b2a5b0a5ba7572a0 0 5 (145367422040525) box30328_3_gram220 box30328_3_gram221
private theorem box30328_3_gram219_checked : box30328_3_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram219_run box30328_3_gram219_left_eq box30328_3_gram219_right_eq box30328_3_gram220_checked box30328_3_gram221_checked

private def box30328_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram218_right.bind (run row30328Orientation.signs 15 0xa3b7b2a7b073b37663b8b376867063708073605265b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_3_gram222_run0 : Option (Grid 12) := box30328_3_gram222_run0Rows.map Grid.ofRows
private theorem box30328_3_gram222_run0_eq : (box30328_3_gram218_right.bind (run row30328Orientation.signs 15 0xa3b7b2a7b073b37663b8b376867063708073605265b765a7b3a787b5ba75)) = box30328_3_gram222_run0 := by decide +kernel

private theorem box30328_3_gram222_run : box30328_3_gram218_right.bind (run row30328Orientation.signs 15 0xa3b7b2a7b073b37663b8b376867063708073605265b765a7b3a787b5ba75) = box30328_3_gram222_run0 :=
  box30328_3_gram222_run0_eq

private def box30328_3_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram222_run0 0 0 0 5 (145367422040525) false).map Grid.toRows)
private def box30328_3_gram222_left : Option (Grid 12) := box30328_3_gram222_leftRows.map Grid.ofRows
private theorem box30328_3_gram222_left_eq : splitChild? row30328Orientation.signs box30328_3_gram222_run0 0 0 0 5 (145367422040525) false = box30328_3_gram222_left := by decide +kernel

private def box30328_3_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram222_run0 0 0 0 5 (145367422040525) true).map Grid.toRows)
private def box30328_3_gram222_right : Option (Grid 12) := box30328_3_gram222_rightRows.map Grid.ofRows
private theorem box30328_3_gram222_right_eq : splitChild? row30328Orientation.signs box30328_3_gram222_run0 0 0 0 5 (145367422040525) true = box30328_3_gram222_right := by decide +kernel

private def box30328_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram222_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a12071203120a3b7a0b782b6b37672b571a5a172b052a1b072a07120b21063b8a0b5b052865021508230))).map Grid.toRows)
private def box30328_3_gram223_run0 : Option (Grid 12) := box30328_3_gram223_run0Rows.map Grid.ofRows
private theorem box30328_3_gram223_run0_eq : (box30328_3_gram222_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a12071203120a3b7a0b782b6b37672b571a5a172b052a1b072a07120b21063b8a0b5b052865021508230)) = box30328_3_gram223_run0 := by decide +kernel

private def box30328_3_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram223_run0.bind (run row30328Orientation.signs 13 0x82656583865382536372653272a032a0531063b8a3b753b731b7))).map Grid.toRows)
private def box30328_3_gram223_run32 : Option (Grid 12) := box30328_3_gram223_run32Rows.map Grid.ofRows
private theorem box30328_3_gram223_run32_eq : (box30328_3_gram223_run0.bind (run row30328Orientation.signs 13 0x82656583865382536372653272a032a0531063b8a3b753b731b7)) = box30328_3_gram223_run32 := by decide +kernel

private theorem box30328_3_gram223_run : box30328_3_gram222_left.bind (run row30328Orientation.signs 45 0x82656583865382536372653272a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a12071203120a3b7a0b782b6b37672b571a5a172b052a1b072a07120b21063b8a0b5b052865021508230) = box30328_3_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x82656583865382536372653272a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a12071203120a3b7a0b782b6b37672b571a5a172b052a1b072a07120b21063b8a0b5b052865021508230 box30328_3_gram223_run0_eq (box30328_3_gram223_run32_eq)

def box30328_3_gram223 : Tree 12 := .close 45 0x82656583865382536372653272a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a12071203120a3b7a0b782b6b37672b571a5a172b052a1b072a07120b21063b8a0b5b052865021508230
private theorem box30328_3_gram223_checked : box30328_3_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram223_run (by decide +kernel)

private def box30328_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram222_right.bind (run row30328Orientation.signs 31 0x70636052637063b86587b37686758765607363708730652063b8867360738052605282508230652063b882b6b37632a086706370b210a0b5b05260522150))).map Grid.toRows)
private def box30328_3_gram224_run0 : Option (Grid 12) := box30328_3_gram224_run0Rows.map Grid.ofRows
private theorem box30328_3_gram224_run0_eq : (box30328_3_gram222_right.bind (run row30328Orientation.signs 31 0x70636052637063b86587b37686758765607363708730652063b8867360738052605282508230652063b882b6b37632a086706370b210a0b5b05260522150)) = box30328_3_gram224_run0 := by decide +kernel

private theorem box30328_3_gram224_run : box30328_3_gram222_right.bind (run row30328Orientation.signs 31 0x70636052637063b86587b37686758765607363708730652063b8867360738052605282508230652063b882b6b37632a086706370b210a0b5b05260522150) = box30328_3_gram224_run0 :=
  box30328_3_gram224_run0_eq

def box30328_3_gram224 : Tree 12 := .close 31 0x70636052637063b86587b37686758765607363708730652063b8867360738052605282508230652063b882b6b37632a086706370b210a0b5b05260522150
private theorem box30328_3_gram224_checked : box30328_3_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram224_run (by decide +kernel)

def box30328_3_gram222 : Tree 12 := .split 15 0xa3b7b2a7b073b37663b8b376867063708073605265b765a7b3a787b5ba75 0 5 (145367422040525) box30328_3_gram223 box30328_3_gram224
private theorem box30328_3_gram222_checked : box30328_3_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram218_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram222_run box30328_3_gram222_left_eq box30328_3_gram222_right_eq box30328_3_gram223_checked box30328_3_gram224_checked

def box30328_3_gram218 : Tree 12 := .split 9 0xa07272a06372a07272a032706120a07272a0 5 7 (-135729048382044) box30328_3_gram219 box30328_3_gram222
private theorem box30328_3_gram218_checked : box30328_3_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram218_run box30328_3_gram218_left_eq box30328_3_gram218_right_eq box30328_3_gram219_checked box30328_3_gram222_checked

private def box30328_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram217_right.bind (run row30328Orientation.signs 32 0x53a73172a07271a5a17272a032a071306572a3723172a07272a032a071a5a372a172a07272a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a03270a07272a0a07272a0a120a07380737230))).map Grid.toRows)
private def box30328_3_gram225_run0 : Option (Grid 12) := box30328_3_gram225_run0Rows.map Grid.ofRows
private theorem box30328_3_gram225_run0_eq : (box30328_3_gram217_right.bind (run row30328Orientation.signs 32 0x53a73172a07271a5a17272a032a071306572a3723172a07272a032a071a5a372a172a07272a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a03270a07272a0a07272a0a120a07380737230)) = box30328_3_gram225_run0 := by decide +kernel

private def box30328_3_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram225_run0.bind (run row30328Orientation.signs 11 0x53a73172a07271a5a17272a032a071306572a3723172))).map Grid.toRows)
private def box30328_3_gram225_run32 : Option (Grid 12) := box30328_3_gram225_run32Rows.map Grid.ofRows
private theorem box30328_3_gram225_run32_eq : (box30328_3_gram225_run0.bind (run row30328Orientation.signs 11 0x53a73172a07271a5a17272a032a071306572a3723172)) = box30328_3_gram225_run32 := by decide +kernel

private theorem box30328_3_gram225_run : box30328_3_gram217_right.bind (run row30328Orientation.signs 43 0x53a73172a07271a5a17272a032a071306572a3723172a07272a032a071a5a372a172a07272a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a03270a07272a0a07272a0a120a07380737230) = box30328_3_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x53a73172a07271a5a17272a032a071306572a3723172a07272a032a071a5a372a172a07272a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a03270a07272a0a07272a0a120a07380737230 box30328_3_gram225_run0_eq (box30328_3_gram225_run32_eq)

private def box30328_3_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram225_run32 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram225_left : Option (Grid 12) := box30328_3_gram225_leftRows.map Grid.ofRows
private theorem box30328_3_gram225_left_eq : splitChild? row30328Orientation.signs box30328_3_gram225_run32 0 0 5 7 (-135729048382044) false = box30328_3_gram225_left := by decide +kernel

private def box30328_3_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram225_run32 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram225_right : Option (Grid 12) := box30328_3_gram225_rightRows.map Grid.ofRows
private theorem box30328_3_gram225_right_eq : splitChild? row30328Orientation.signs box30328_3_gram225_run32 0 0 5 7 (-135729048382044) true = box30328_3_gram225_right := by decide +kernel

private def box30328_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram225_left.bind (run row30328Orientation.signs 32 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6b073a3726372b052a8b0b3a0b2a072a032a08650823065205310a0b53172b052605286a0b2a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310))).map Grid.toRows)
private def box30328_3_gram226_run0 : Option (Grid 12) := box30328_3_gram226_run0Rows.map Grid.ofRows
private theorem box30328_3_gram226_run0_eq : (box30328_3_gram225_left.bind (run row30328Orientation.signs 32 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6b073a3726372b052a8b0b3a0b2a072a032a08650823065205310a0b53172b052605286a0b2a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310)) = box30328_3_gram226_run0 := by decide +kernel

private def box30328_3_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram226_run0.bind (run row30328Orientation.signs 16 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6))).map Grid.toRows)
private def box30328_3_gram226_run32 : Option (Grid 12) := box30328_3_gram226_run32Rows.map Grid.ofRows
private theorem box30328_3_gram226_run32_eq : (box30328_3_gram226_run0.bind (run row30328Orientation.signs 16 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6)) = box30328_3_gram226_run32 := by decide +kernel

private theorem box30328_3_gram226_run : box30328_3_gram225_left.bind (run row30328Orientation.signs 48 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6b073a3726372b052a8b0b3a0b2a072a032a08650823065205310a0b53172b052605286a0b2a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310) = box30328_3_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6b073a3726372b052a8b0b3a0b2a072a032a08650823065205310a0b53172b052605286a0b2a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310 box30328_3_gram226_run0_eq (box30328_3_gram226_run32_eq)

def box30328_3_gram226 : Tree 12 := .close 48 0x632060b832a780b6728680738253873287b086b086a0a830873053b782b680b6b073a3726372b052a8b0b3a0b2a072a032a08650823065205310a0b53172b052605286a0b2a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310
private theorem box30328_3_gram226_checked : box30328_3_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram226_run (by decide +kernel)

private def box30328_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram225_right.bind (run row30328Orientation.signs 32 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a571a5a1758673b0738073a853a6726372b0526052b27132a07130531063b8a8b7a3b753b7a1b731b7b3a787b5b3a5b1a571a5ba758675a372a17272a071305310))).map Grid.toRows)
private def box30328_3_gram227_run0 : Option (Grid 12) := box30328_3_gram227_run0Rows.map Grid.ofRows
private theorem box30328_3_gram227_run0_eq : (box30328_3_gram225_right.bind (run row30328Orientation.signs 32 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a571a5a1758673b0738073a853a6726372b0526052b27132a07130531063b8a8b7a3b753b7a1b731b7b3a787b5b3a5b1a571a5ba758675a372a17272a071305310)) = box30328_3_gram227_run0 := by decide +kernel

private def box30328_3_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram227_run0.bind (run row30328Orientation.signs 19 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a5))).map Grid.toRows)
private def box30328_3_gram227_run32 : Option (Grid 12) := box30328_3_gram227_run32Rows.map Grid.ofRows
private theorem box30328_3_gram227_run32_eq : (box30328_3_gram227_run0.bind (run row30328Orientation.signs 19 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a5)) = box30328_3_gram227_run32 := by decide +kernel

private theorem box30328_3_gram227_run : box30328_3_gram225_right.bind (run row30328Orientation.signs 51 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a571a5a1758673b0738073a853a6726372b0526052b27132a07130531063b8a8b7a3b753b7a1b731b7b3a787b5b3a5b1a571a5ba758675a372a17272a071305310) = box30328_3_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a571a5a1758673b0738073a853a6726372b0526052b27132a07130531063b8a8b7a3b753b7a1b731b7b3a787b5b3a5b1a571a5ba758675a372a17272a071305310 box30328_3_gram227_run0_eq (box30328_3_gram227_run32_eq)

def box30328_3_gram227 : Tree 12 := .close 51 0x652060b880b66583b07360736372b05286b086a0b3105310b210321063b853b731b7b3a5b1a571a5a1758673b0738073a853a6726372b0526052b27132a07130531063b8a8b7a3b753b7a1b731b7b3a787b5b3a5b1a571a5ba758675a372a17272a071305310
private theorem box30328_3_gram227_checked : box30328_3_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram227_run (by decide +kernel)

def box30328_3_gram225 : Tree 12 := .split 43 0x53a73172a07271a5a17272a032a071306572a3723172a07272a032a071a5a372a172a07272a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a03270a07272a0a07272a0a120a07380737230 5 7 (-135729048382044) box30328_3_gram226 box30328_3_gram227
private theorem box30328_3_gram225_checked : box30328_3_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram217_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram225_run box30328_3_gram225_left_eq box30328_3_gram225_right_eq box30328_3_gram226_checked box30328_3_gram227_checked

def box30328_3_gram217 : Tree 12 := .split 2 0xa0522150 0 7 (133535555458154) box30328_3_gram218 box30328_3_gram225
private theorem box30328_3_gram217_checked : box30328_3_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram207_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram217_run box30328_3_gram217_left_eq box30328_3_gram217_right_eq box30328_3_gram218_checked box30328_3_gram225_checked

def box30328_3_gram207 : Tree 12 := .split 0 0x0 0 5 (133535555458154) box30328_3_gram208 box30328_3_gram217
theorem box30328_3_gram207_checked : box30328_3_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram207_run box30328_3_gram207_left_eq box30328_3_gram207_right_eq box30328_3_gram208_checked box30328_3_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

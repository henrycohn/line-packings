module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram210_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram211_run0 : Option (Grid 12) := box30328_12_gram211_run0Rows.map Grid.ofRows
private theorem box30328_12_gram211_run0_eq : (box30328_12_gram210_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_12_gram211_run0 := by decide +kernel

private theorem box30328_12_gram211_run : box30328_12_gram210_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_12_gram211_run0 :=
  box30328_12_gram211_run0_eq

private def box30328_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram211_run0 0 0 0 5 (182923577977626) false).map Grid.toRows)
private def box30328_12_gram211_left : Option (Grid 12) := box30328_12_gram211_leftRows.map Grid.ofRows
private theorem box30328_12_gram211_left_eq : splitChild? row30328Orientation.signs box30328_12_gram211_run0 0 0 0 5 (182923577977626) false = box30328_12_gram211_left := by decide +kernel

private def box30328_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram211_run0 0 0 0 5 (182923577977626) true).map Grid.toRows)
private def box30328_12_gram211_right : Option (Grid 12) := box30328_12_gram211_rightRows.map Grid.ofRows
private theorem box30328_12_gram211_right_eq : splitChild? row30328Orientation.signs box30328_12_gram211_run0 0 0 0 5 (182923577977626) true = box30328_12_gram211_right := by decide +kernel

private def box30328_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram211_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_12_gram212_run0 : Option (Grid 12) := box30328_12_gram212_run0Rows.map Grid.ofRows
private theorem box30328_12_gram212_run0_eq : (box30328_12_gram211_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_12_gram212_run0 := by decide +kernel

private theorem box30328_12_gram212_run : box30328_12_gram211_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_12_gram212_run0 :=
  box30328_12_gram212_run0_eq

private def box30328_12_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram212_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram212_left : Option (Grid 12) := box30328_12_gram212_leftRows.map Grid.ofRows
private theorem box30328_12_gram212_left_eq : splitChild? row30328Orientation.signs box30328_12_gram212_run0 0 0 0 7 (89861023753827) false = box30328_12_gram212_left := by decide +kernel

private def box30328_12_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram212_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram212_right : Option (Grid 12) := box30328_12_gram212_rightRows.map Grid.ofRows
private theorem box30328_12_gram212_right_eq : splitChild? row30328Orientation.signs box30328_12_gram212_run0 0 0 0 7 (89861023753827) true = box30328_12_gram212_right := by decide +kernel

private theorem box30328_12_gram213_run : box30328_12_gram212_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram212_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram212_left

private def box30328_12_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram212_left 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram213_left : Option (Grid 12) := box30328_12_gram213_leftRows.map Grid.ofRows
private theorem box30328_12_gram213_left_eq : splitChild? row30328Orientation.signs box30328_12_gram212_left 0 0 5 7 (-184144349647361) false = box30328_12_gram213_left := by decide +kernel

private def box30328_12_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram212_left 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram213_right : Option (Grid 12) := box30328_12_gram213_rightRows.map Grid.ofRows
private theorem box30328_12_gram213_right_eq : splitChild? row30328Orientation.signs box30328_12_gram212_left 0 0 5 7 (-184144349647361) true = box30328_12_gram213_right := by decide +kernel

private def box30328_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram213_left.bind (run row30328Orientation.signs 16 0xb0a56372a051a1b0327072b5a0b5b052b27172b5b2a571a5b0a5ba7572507150))).map Grid.toRows)
private def box30328_12_gram214_run0 : Option (Grid 12) := box30328_12_gram214_run0Rows.map Grid.ofRows
private theorem box30328_12_gram214_run0_eq : (box30328_12_gram213_left.bind (run row30328Orientation.signs 16 0xb0a56372a051a1b0327072b5a0b5b052b27172b5b2a571a5b0a5ba7572507150)) = box30328_12_gram214_run0 := by decide +kernel

private theorem box30328_12_gram214_run : box30328_12_gram213_left.bind (run row30328Orientation.signs 16 0xb0a56372a051a1b0327072b5a0b5b052b27172b5b2a571a5b0a5ba7572507150) = box30328_12_gram214_run0 :=
  box30328_12_gram214_run0_eq

private def box30328_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram214_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram214_left : Option (Grid 12) := box30328_12_gram214_leftRows.map Grid.ofRows
private theorem box30328_12_gram214_left_eq : splitChild? row30328Orientation.signs box30328_12_gram214_run0 0 0 0 5 (171290758699651) false = box30328_12_gram214_left := by decide +kernel

private def box30328_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram214_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram214_right : Option (Grid 12) := box30328_12_gram214_rightRows.map Grid.ofRows
private theorem box30328_12_gram214_right_eq : splitChild? row30328Orientation.signs box30328_12_gram214_run0 0 0 0 5 (171290758699651) true = box30328_12_gram214_right := by decide +kernel

private def box30328_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram214_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b582b5a6b0a1b071b0b2a072a032a0b37072b5a0b5b1a571a5b0a56072b052a2b1a051ba2187b0a1b0b3a0b2a072a0a370a0b5b0a5b052a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_12_gram215_run0 : Option (Grid 12) := box30328_12_gram215_run0Rows.map Grid.ofRows
private theorem box30328_12_gram215_run0_eq : (box30328_12_gram214_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b582b5a6b0a1b071b0b2a072a032a0b37072b5a0b5b1a571a5b0a56072b052a2b1a051ba2187b0a1b0b3a0b2a072a0a370a0b5b0a5b052a051ba21a1b0b2a02150)) = box30328_12_gram215_run0 := by decide +kernel

private def box30328_12_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram215_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b5))).map Grid.toRows)
private def box30328_12_gram215_run32 : Option (Grid 12) := box30328_12_gram215_run32Rows.map Grid.ofRows
private theorem box30328_12_gram215_run32_eq : (box30328_12_gram215_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b5)) = box30328_12_gram215_run32 := by decide +kernel

private def box30328_12_gram215_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram215_run32.bind (run row30328Orientation.signs 14 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a0))).map Grid.toRows)
private def box30328_12_gram215_run64 : Option (Grid 12) := box30328_12_gram215_run64Rows.map Grid.ofRows
private theorem box30328_12_gram215_run64_eq : (box30328_12_gram215_run32.bind (run row30328Orientation.signs 14 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a0)) = box30328_12_gram215_run64 := by decide +kernel

private theorem box30328_12_gram215_run : box30328_12_gram214_left.bind (run row30328Orientation.signs 78 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b582b5a6b0a1b071b0b2a072a032a0b37072b5a0b5b1a571a5b0a56072b052a2b1a051ba2187b0a1b0b3a0b2a072a0a370a0b5b0a5b052a051ba21a1b0b2a02150) = box30328_12_gram215_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b582b5a6b0a1b071b0b2a072a032a0b37072b5a0b5b1a571a5b0a56072b052a2b1a051ba2187b0a1b0b3a0b2a072a0a370a0b5b0a5b052a051ba21a1b0b2a02150 box30328_12_gram215_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b5 box30328_12_gram215_run32_eq (box30328_12_gram215_run64_eq))

def box30328_12_gram215 : Tree 12 := .close 78 0x61a9918498729172817261728732a6b082b68653825365b297a2b2a072a032a0867063b8a2b5a0b5b0a580738753a3726072b052a051ba21b2a082a072a032a06370531086ba8073a8538753a37231705310a8b753b731b792a6a2b582b5a6b0a1b071b0b2a072a032a0b37072b5a0b5b1a571a5b0a56072b052a2b1a051ba2187b0a1b0b3a0b2a072a0a370a0b5b0a5b052a051ba21a1b0b2a02150
private theorem box30328_12_gram215_checked : box30328_12_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram215_run (by decide +kernel)

private def box30328_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram214_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram216_run0 : Option (Grid 12) := box30328_12_gram216_run0Rows.map Grid.ofRows
private theorem box30328_12_gram216_run0_eq : (box30328_12_gram214_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram216_run0 := by decide +kernel

private theorem box30328_12_gram216_run : box30328_12_gram214_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram216_run0 :=
  box30328_12_gram216_run0_eq

def box30328_12_gram216 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram216_checked : box30328_12_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram216_run (by decide +kernel)

def box30328_12_gram214 : Tree 12 := .split 16 0xb0a56372a051a1b0327072b5a0b5b052b27172b5b2a571a5b0a5ba7572507150 0 5 (171290758699651) box30328_12_gram215 box30328_12_gram216
private theorem box30328_12_gram214_checked : box30328_12_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram214_run box30328_12_gram214_left_eq box30328_12_gram214_right_eq box30328_12_gram215_checked box30328_12_gram216_checked

private def box30328_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram213_right.bind (run row30328Orientation.signs 32 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b271b071a051a1b071b072a0327072b571a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram217_run0 : Option (Grid 12) := box30328_12_gram217_run0Rows.map Grid.ofRows
private theorem box30328_12_gram217_run0_eq : (box30328_12_gram213_right.bind (run row30328Orientation.signs 32 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b271b071a051a1b071b072a0327072b571a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_12_gram217_run0 := by decide +kernel

private def box30328_12_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram217_run0.bind (run row30328Orientation.signs 28 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270))).map Grid.toRows)
private def box30328_12_gram217_run32 : Option (Grid 12) := box30328_12_gram217_run32Rows.map Grid.ofRows
private theorem box30328_12_gram217_run32_eq : (box30328_12_gram217_run0.bind (run row30328Orientation.signs 28 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270)) = box30328_12_gram217_run32 := by decide +kernel

private theorem box30328_12_gram217_run : box30328_12_gram213_right.bind (run row30328Orientation.signs 60 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b271b071a051a1b071b072a0327072b571a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_12_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b271b071a051a1b071b072a0327072b571a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_12_gram217_run0_eq (box30328_12_gram217_run32_eq)

private def box30328_12_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram217_run32 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram217_left : Option (Grid 12) := box30328_12_gram217_leftRows.map Grid.ofRows
private theorem box30328_12_gram217_left_eq : splitChild? row30328Orientation.signs box30328_12_gram217_run32 0 0 0 5 (171290758699651) false = box30328_12_gram217_left := by decide +kernel

private def box30328_12_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram217_run32 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram217_right : Option (Grid 12) := box30328_12_gram217_rightRows.map Grid.ofRows
private theorem box30328_12_gram217_right_eq : splitChild? row30328Orientation.signs box30328_12_gram217_run32 0 0 0 5 (171290758699651) true = box30328_12_gram217_right := by decide +kernel

private def box30328_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram217_left.bind (run row30328Orientation.signs 32 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051ba21a6b071b072a032a0b3703170b31092a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051ba21a1b071b065a072a032a06072b052a0512150))).map Grid.toRows)
private def box30328_12_gram218_run0 : Option (Grid 12) := box30328_12_gram218_run0Rows.map Grid.ofRows
private theorem box30328_12_gram218_run0_eq : (box30328_12_gram217_left.bind (run row30328Orientation.signs 32 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051ba21a6b071b072a032a0b3703170b31092a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051ba21a1b071b065a072a032a06072b052a0512150)) = box30328_12_gram218_run0 := by decide +kernel

private def box30328_12_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram218_run0.bind (run row30328Orientation.signs 32 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051))).map Grid.toRows)
private def box30328_12_gram218_run32 : Option (Grid 12) := box30328_12_gram218_run32Rows.map Grid.ofRows
private theorem box30328_12_gram218_run32_eq : (box30328_12_gram218_run0.bind (run row30328Orientation.signs 32 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051)) = box30328_12_gram218_run32 := by decide +kernel

private def box30328_12_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram218_run32.bind (run row30328Orientation.signs 30 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2))).map Grid.toRows)
private def box30328_12_gram218_run64 : Option (Grid 12) := box30328_12_gram218_run64Rows.map Grid.ofRows
private theorem box30328_12_gram218_run64_eq : (box30328_12_gram218_run32.bind (run row30328Orientation.signs 30 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2)) = box30328_12_gram218_run64 := by decide +kernel

private theorem box30328_12_gram218_run : box30328_12_gram217_left.bind (run row30328Orientation.signs 94 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051ba21a6b071b072a032a0b3703170b31092a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051ba21a1b071b065a072a032a06072b052a0512150) = box30328_12_gram218_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051ba21a6b071b072a032a0b3703170b31092a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051ba21a1b071b065a072a032a06072b052a0512150 box30328_12_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051 box30328_12_gram218_run32_eq (box30328_12_gram218_run64_eq))

def box30328_12_gram218 : Tree 12 := .close 94 0x71967186817681949184865397a2987263729172817261728732653271b072a032a061a963b853b782b692a6b1a582a386738273a8538753a25397a2a672a3726372a1729172a072a051ba21a6b071b072a032a0b370b310531063b8a8b753b792a6a2b5b1a597a2a672a372a172a0726072b05286b1b271b071a051ba21a6b071b072a032a0b3703170b31092a6a2b5b1a5a672a372a17261723172a0726072b052b271b071a051ba21a1b071b065a072a032a06072b052a0512150
private theorem box30328_12_gram218_checked : box30328_12_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram217_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram218_run (by decide +kernel)

private def box30328_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram217_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a032a03170b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052b271a051ba21a1b071b072a032a02150))).map Grid.toRows)
private def box30328_12_gram219_run0 : Option (Grid 12) := box30328_12_gram219_run0Rows.map Grid.ofRows
private theorem box30328_12_gram219_run0_eq : (box30328_12_gram217_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a032a03170b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052b271a051ba21a1b071b072a032a02150)) = box30328_12_gram219_run0 := by decide +kernel

private def box30328_12_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram219_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a0))).map Grid.toRows)
private def box30328_12_gram219_run32 : Option (Grid 12) := box30328_12_gram219_run32Rows.map Grid.ofRows
private theorem box30328_12_gram219_run32_eq : (box30328_12_gram219_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a0)) = box30328_12_gram219_run32 := by decide +kernel

private def box30328_12_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram219_run32.bind (run row30328Orientation.signs 16 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5))).map Grid.toRows)
private def box30328_12_gram219_run64 : Option (Grid 12) := box30328_12_gram219_run64Rows.map Grid.ofRows
private theorem box30328_12_gram219_run64_eq : (box30328_12_gram219_run32.bind (run row30328Orientation.signs 16 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5)) = box30328_12_gram219_run64 := by decide +kernel

private theorem box30328_12_gram219_run : box30328_12_gram217_right.bind (run row30328Orientation.signs 80 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a032a03170b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052b271a051ba21a1b071b072a032a02150) = box30328_12_gram219_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a032a03170b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052b271a051ba21a1b071b072a032a02150 box30328_12_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a0 box30328_12_gram219_run32_eq (box30328_12_gram219_run64_eq))

def box30328_12_gram219 : Tree 12 := .close 80 0x9184987291728172873271b072a032a082b68653825397a263b853b792a6a2b5a0b5b1a5b0a5867382738753a6726572a372b052a051ba21a6b0a1b0b2a072a032a0b37063706520b310531063b8a3726072b05286b1a051ba21a1b0b2a072a032a03170b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052b271a051ba21a1b071b072a032a02150
private theorem box30328_12_gram219_checked : box30328_12_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram219_run (by decide +kernel)

def box30328_12_gram217 : Tree 12 := .split 60 0xa372a072b052a051a1b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b271b071a051a1b071b072a0327072b571a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (171290758699651) box30328_12_gram218 box30328_12_gram219
private theorem box30328_12_gram217_checked : box30328_12_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram217_run box30328_12_gram217_left_eq box30328_12_gram217_right_eq box30328_12_gram218_checked box30328_12_gram219_checked

def box30328_12_gram213 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram214 box30328_12_gram217
private theorem box30328_12_gram213_checked : box30328_12_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram213_run box30328_12_gram213_left_eq box30328_12_gram213_right_eq box30328_12_gram214_checked box30328_12_gram217_checked

private def box30328_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram212_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_12_gram220_run0 : Option (Grid 12) := box30328_12_gram220_run0Rows.map Grid.ofRows
private theorem box30328_12_gram220_run0_eq : (box30328_12_gram212_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_12_gram220_run0 := by decide +kernel

private theorem box30328_12_gram220_run : box30328_12_gram212_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_12_gram220_run0 :=
  box30328_12_gram220_run0_eq

private def box30328_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram220_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram220_left : Option (Grid 12) := box30328_12_gram220_leftRows.map Grid.ofRows
private theorem box30328_12_gram220_left_eq : splitChild? row30328Orientation.signs box30328_12_gram220_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram220_left := by decide +kernel

private def box30328_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram220_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram220_right : Option (Grid 12) := box30328_12_gram220_rightRows.map Grid.ofRows
private theorem box30328_12_gram220_right_eq : splitChild? row30328Orientation.signs box30328_12_gram220_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram220_right := by decide +kernel

private def box30328_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram220_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram221_run0 : Option (Grid 12) := box30328_12_gram221_run0Rows.map Grid.ofRows
private theorem box30328_12_gram221_run0_eq : (box30328_12_gram220_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram221_run0 := by decide +kernel

private theorem box30328_12_gram221_run : box30328_12_gram220_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram221_run0 :=
  box30328_12_gram221_run0_eq

def box30328_12_gram221 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram221_checked : box30328_12_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram220_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram221_run (by decide +kernel)

private def box30328_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram220_right.bind (run row30328Orientation.signs 17 0x72b5a0b5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_12_gram222_run0 : Option (Grid 12) := box30328_12_gram222_run0Rows.map Grid.ofRows
private theorem box30328_12_gram222_run0_eq : (box30328_12_gram220_right.bind (run row30328Orientation.signs 17 0x72b5a0b5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052)) = box30328_12_gram222_run0 := by decide +kernel

private theorem box30328_12_gram222_run : box30328_12_gram220_right.bind (run row30328Orientation.signs 17 0x72b5a0b5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052) = box30328_12_gram222_run0 :=
  box30328_12_gram222_run0_eq

private def box30328_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram222_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram222_left : Option (Grid 12) := box30328_12_gram222_leftRows.map Grid.ofRows
private theorem box30328_12_gram222_left_eq : splitChild? row30328Orientation.signs box30328_12_gram222_run0 0 0 0 5 (171290758699651) false = box30328_12_gram222_left := by decide +kernel

private def box30328_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram222_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram222_right : Option (Grid 12) := box30328_12_gram222_rightRows.map Grid.ofRows
private theorem box30328_12_gram222_right_eq : splitChild? row30328Orientation.signs box30328_12_gram222_run0 0 0 0 5 (171290758699651) true = box30328_12_gram222_right := by decide +kernel

private def box30328_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram222_left.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b3a0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072502150))).map Grid.toRows)
private def box30328_12_gram223_run0 : Option (Grid 12) := box30328_12_gram223_run0Rows.map Grid.ofRows
private theorem box30328_12_gram223_run0_eq : (box30328_12_gram222_left.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b3a0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072502150)) = box30328_12_gram223_run0 := by decide +kernel

private def box30328_12_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram223_run0.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052))).map Grid.toRows)
private def box30328_12_gram223_run32 : Option (Grid 12) := box30328_12_gram223_run32Rows.map Grid.ofRows
private theorem box30328_12_gram223_run32_eq : (box30328_12_gram223_run0.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052)) = box30328_12_gram223_run32 := by decide +kernel

private def box30328_12_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram223_run32.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a063708230))).map Grid.toRows)
private def box30328_12_gram223_run64 : Option (Grid 12) := box30328_12_gram223_run64Rows.map Grid.ofRows
private theorem box30328_12_gram223_run64_eq : (box30328_12_gram223_run32.bind (run row30328Orientation.signs 32 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a063708230)) = box30328_12_gram223_run64 := by decide +kernel

private def box30328_12_gram223_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram223_run64.bind (run row30328Orientation.signs 7 0x7086768587656583708380736073))).map Grid.toRows)
private def box30328_12_gram223_run96 : Option (Grid 12) := box30328_12_gram223_run96Rows.map Grid.ofRows
private theorem box30328_12_gram223_run96_eq : (box30328_12_gram223_run64.bind (run row30328Orientation.signs 7 0x7086768587656583708380736073)) = box30328_12_gram223_run96 := by decide +kernel

private theorem box30328_12_gram223_run : box30328_12_gram222_left.bind (run row30328Orientation.signs 103 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b3a0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072502150) = box30328_12_gram223_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b3a0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072502150 box30328_12_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052 box30328_12_gram223_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a063708230 box30328_12_gram223_run64_eq (box30328_12_gram223_run96_eq)))

def box30328_12_gram223 : Tree 12 := .close 103 0x708676858765658370838073607386535382805260528532653287b06370873063b8658782b6607382535382805286b08670873063b882b6867380738762805263b882b6825386a032a0637082308073a8538753a672a372607232a053103170a8b753b771a5a3723172a1b032a0b37072b5a0b5a372b052a05187b0a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b3a0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a032a0a370a0b5b0a5b052a051a1b0b2a072502150
private theorem box30328_12_gram223_checked : box30328_12_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram223_run (by decide +kernel)

private def box30328_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram222_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram224_run0 : Option (Grid 12) := box30328_12_gram224_run0Rows.map Grid.ofRows
private theorem box30328_12_gram224_run0_eq : (box30328_12_gram222_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram224_run0 := by decide +kernel

private theorem box30328_12_gram224_run : box30328_12_gram222_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram224_run0 :=
  box30328_12_gram224_run0_eq

def box30328_12_gram224 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram224_checked : box30328_12_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram224_run (by decide +kernel)

def box30328_12_gram222 : Tree 12 := .split 17 0x72b5a0b5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052 0 5 (171290758699651) box30328_12_gram223 box30328_12_gram224
private theorem box30328_12_gram222_checked : box30328_12_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram220_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram222_run box30328_12_gram222_left_eq box30328_12_gram222_right_eq box30328_12_gram223_checked box30328_12_gram224_checked

def box30328_12_gram220 : Tree 12 := .split 1 0xa073 5 7 (-184144349647361) box30328_12_gram221 box30328_12_gram222
private theorem box30328_12_gram220_checked : box30328_12_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram212_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram220_run box30328_12_gram220_left_eq box30328_12_gram220_right_eq box30328_12_gram221_checked box30328_12_gram222_checked

def box30328_12_gram212 : Tree 12 := .split 2 0x61202150 0 7 (89861023753827) box30328_12_gram213 box30328_12_gram220
private theorem box30328_12_gram212_checked : box30328_12_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram212_run box30328_12_gram212_left_eq box30328_12_gram212_right_eq box30328_12_gram213_checked box30328_12_gram220_checked

private def box30328_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram211_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram225_run0 : Option (Grid 12) := box30328_12_gram225_run0Rows.map Grid.ofRows
private theorem box30328_12_gram225_run0_eq : (box30328_12_gram211_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram225_run0 := by decide +kernel

private theorem box30328_12_gram225_run : box30328_12_gram211_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram225_run0 :=
  box30328_12_gram225_run0_eq

private def box30328_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram225_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram225_left : Option (Grid 12) := box30328_12_gram225_leftRows.map Grid.ofRows
private theorem box30328_12_gram225_left_eq : splitChild? row30328Orientation.signs box30328_12_gram225_run0 0 0 0 7 (89861023753827) false = box30328_12_gram225_left := by decide +kernel

private def box30328_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram225_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram225_right : Option (Grid 12) := box30328_12_gram225_rightRows.map Grid.ofRows
private theorem box30328_12_gram225_right_eq : splitChild? row30328Orientation.signs box30328_12_gram225_run0 0 0 0 7 (89861023753827) true = box30328_12_gram225_right := by decide +kernel

private def box30328_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram225_left.bind (run row30328Orientation.signs 4 0x72b571a572507150))).map Grid.toRows)
private def box30328_12_gram226_run0 : Option (Grid 12) := box30328_12_gram226_run0Rows.map Grid.ofRows
private theorem box30328_12_gram226_run0_eq : (box30328_12_gram225_left.bind (run row30328Orientation.signs 4 0x72b571a572507150)) = box30328_12_gram226_run0 := by decide +kernel

private theorem box30328_12_gram226_run : box30328_12_gram225_left.bind (run row30328Orientation.signs 4 0x72b571a572507150) = box30328_12_gram226_run0 :=
  box30328_12_gram226_run0_eq

private def box30328_12_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram226_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram226_left : Option (Grid 12) := box30328_12_gram226_leftRows.map Grid.ofRows
private theorem box30328_12_gram226_left_eq : splitChild? row30328Orientation.signs box30328_12_gram226_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram226_left := by decide +kernel

private def box30328_12_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram226_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram226_right : Option (Grid 12) := box30328_12_gram226_rightRows.map Grid.ofRows
private theorem box30328_12_gram226_right_eq : splitChild? row30328Orientation.signs box30328_12_gram226_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram226_right := by decide +kernel

private def box30328_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram226_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram227_run0 : Option (Grid 12) := box30328_12_gram227_run0Rows.map Grid.ofRows
private theorem box30328_12_gram227_run0_eq : (box30328_12_gram226_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram227_run0 := by decide +kernel

private theorem box30328_12_gram227_run : box30328_12_gram226_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram227_run0 :=
  box30328_12_gram227_run0_eq

def box30328_12_gram227 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram227_checked : box30328_12_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram227_run (by decide +kernel)

private def box30328_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram226_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b88673b3a263b88673ba2121ba63b8a0b5b3a2a0b186706370a372a1726072b052b271327072b571a56372a172b271327072b571a5ba7580738753a172b2715370))).map Grid.toRows)
private def box30328_12_gram228_run0 : Option (Grid 12) := box30328_12_gram228_run0Rows.map Grid.ofRows
private theorem box30328_12_gram228_run0_eq : (box30328_12_gram226_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b88673b3a263b88673ba2121ba63b8a0b5b3a2a0b186706370a372a1726072b052b271327072b571a56372a172b271327072b571a5ba7580738753a172b2715370)) = box30328_12_gram228_run0 := by decide +kernel

private def box30328_12_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram228_run0.bind (run row30328Orientation.signs 16 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b8))).map Grid.toRows)
private def box30328_12_gram228_run32 : Option (Grid 12) := box30328_12_gram228_run32Rows.map Grid.ofRows
private theorem box30328_12_gram228_run32_eq : (box30328_12_gram228_run0.bind (run row30328Orientation.signs 16 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b8)) = box30328_12_gram228_run32 := by decide +kernel

private theorem box30328_12_gram228_run : box30328_12_gram226_right.bind (run row30328Orientation.signs 48 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b88673b3a263b88673ba2121ba63b8a0b5b3a2a0b186706370a372a1726072b052b271327072b571a56372a172b271327072b571a5ba7580738753a172b2715370) = box30328_12_gram228_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b88673b3a263b88673ba2121ba63b8a0b5b3a2a0b186706370a372a1726072b052b271327072b571a56372a172b271327072b571a5ba7580738753a172b2715370 box30328_12_gram228_run0_eq (box30328_12_gram228_run32_eq)

private def box30328_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram228_run32 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram228_left : Option (Grid 12) := box30328_12_gram228_leftRows.map Grid.ofRows
private theorem box30328_12_gram228_left_eq : splitChild? row30328Orientation.signs box30328_12_gram228_run32 0 0 0 5 (194556397255601) false = box30328_12_gram228_left := by decide +kernel

private def box30328_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram228_run32 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram228_right : Option (Grid 12) := box30328_12_gram228_rightRows.map Grid.ofRows
private theorem box30328_12_gram228_right_eq : splitChild? row30328Orientation.signs box30328_12_gram228_run32 0 0 0 5 (194556397255601) true = box30328_12_gram228_right := by decide +kernel

private def box30328_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram228_left.bind (run row30328Orientation.signs 32 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051ba21a1b0b2a082a063706520531063b882b6a2b5a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052a2b1b271a051ba21a1b053703270725071502150))).map Grid.toRows)
private def box30328_12_gram229_run0 : Option (Grid 12) := box30328_12_gram229_run0Rows.map Grid.ofRows
private theorem box30328_12_gram229_run0_eq : (box30328_12_gram228_left.bind (run row30328Orientation.signs 32 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051ba21a1b0b2a082a063706520531063b882b6a2b5a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052a2b1b271a051ba21a1b053703270725071502150)) = box30328_12_gram229_run0 := by decide +kernel

private def box30328_12_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram229_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051))).map Grid.toRows)
private def box30328_12_gram229_run32 : Option (Grid 12) := box30328_12_gram229_run32Rows.map Grid.ofRows
private theorem box30328_12_gram229_run32_eq : (box30328_12_gram229_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051)) = box30328_12_gram229_run32 := by decide +kernel

private def box30328_12_gram229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram229_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b8))).map Grid.toRows)
private def box30328_12_gram229_run64 : Option (Grid 12) := box30328_12_gram229_run64Rows.map Grid.ofRows
private theorem box30328_12_gram229_run64_eq : (box30328_12_gram229_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b8)) = box30328_12_gram229_run64 := by decide +kernel

private theorem box30328_12_gram229_run : box30328_12_gram228_left.bind (run row30328Orientation.signs 86 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051ba21a1b0b2a082a063706520531063b882b6a2b5a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052a2b1b271a051ba21a1b053703270725071502150) = box30328_12_gram229_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051ba21a1b0b2a082a063706520531063b882b6a2b5a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052a2b1b271a051ba21a1b053703270725071502150 box30328_12_gram229_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051 box30328_12_gram229_run32_eq (box30328_12_gram229_run64_eq))

def box30328_12_gram229 : Tree 12 := .close 86 0x9184987291728172873082b692a672b571a580738653825365b297a2805287b0a6b0a1b0b2a032a0531063b831b782b692a6a2b5a0b5b1a5b0a58653a6728672a372b0528052a051ba21a6b0a1b0b2a0b31063b882b6a2b5a0b5b1a5b0a5867387538253b3a2a372b052a051ba21a1b0b2a082a063706520531063b882b6a2b5a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052a2b1b271a051ba21a1b053703270725071502150
private theorem box30328_12_gram229_checked : box30328_12_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram229_run (by decide +kernel)

private def box30328_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram228_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram230_run0 : Option (Grid 12) := box30328_12_gram230_run0Rows.map Grid.ofRows
private theorem box30328_12_gram230_run0_eq : (box30328_12_gram228_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram230_run0 := by decide +kernel

private theorem box30328_12_gram230_run : box30328_12_gram228_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram230_run0 :=
  box30328_12_gram230_run0_eq

def box30328_12_gram230 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram230_checked : box30328_12_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram230_run (by decide +kernel)

def box30328_12_gram228 : Tree 12 := .split 48 0x63b8a8b7a0b5b0a58673b3a2b0a2a0b1ba21a1b063b8a0b5b0a58673b0a263b88673b3a263b88673ba2121ba63b8a0b5b3a2a0b186706370a372a1726072b052b271327072b571a56372a172b271327072b571a5ba7580738753a172b2715370 0 5 (194556397255601) box30328_12_gram229 box30328_12_gram230
private theorem box30328_12_gram228_checked : box30328_12_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram228_run box30328_12_gram228_left_eq box30328_12_gram228_right_eq box30328_12_gram229_checked box30328_12_gram230_checked

def box30328_12_gram226 : Tree 12 := .split 4 0x72b571a572507150 5 7 (-184144349647361) box30328_12_gram227 box30328_12_gram228
private theorem box30328_12_gram226_checked : box30328_12_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram226_run box30328_12_gram226_left_eq box30328_12_gram226_right_eq box30328_12_gram227_checked box30328_12_gram228_checked

private def box30328_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram225_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram231_run0 : Option (Grid 12) := box30328_12_gram231_run0Rows.map Grid.ofRows
private theorem box30328_12_gram231_run0_eq : (box30328_12_gram225_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram231_run0 := by decide +kernel

private theorem box30328_12_gram231_run : box30328_12_gram225_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram231_run0 :=
  box30328_12_gram231_run0_eq

def box30328_12_gram231 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram231_checked : box30328_12_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram231_run (by decide +kernel)

def box30328_12_gram225 : Tree 12 := .split 1 0x2150 0 7 (89861023753827) box30328_12_gram226 box30328_12_gram231
private theorem box30328_12_gram225_checked : box30328_12_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram225_run box30328_12_gram225_left_eq box30328_12_gram225_right_eq box30328_12_gram226_checked box30328_12_gram231_checked

def box30328_12_gram211 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (182923577977626) box30328_12_gram212 box30328_12_gram225
theorem box30328_12_gram211_checked : box30328_12_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram211_run box30328_12_gram211_left_eq box30328_12_gram211_right_eq box30328_12_gram212_checked box30328_12_gram225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

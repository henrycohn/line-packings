module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram179_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_0_gram213_run0 : Option (Grid 12) := box30328_0_gram213_run0Rows.map Grid.ofRows
private theorem box30328_0_gram213_run0_eq : (box30328_0_gram179_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_0_gram213_run0 := by decide +kernel

private theorem box30328_0_gram213_run : box30328_0_gram179_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_0_gram213_run0 :=
  box30328_0_gram213_run0_eq

private def box30328_0_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram213_run0 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram213_left : Option (Grid 12) := box30328_0_gram213_leftRows.map Grid.ofRows
private theorem box30328_0_gram213_left_eq : splitChild? row30328Orientation.signs box30328_0_gram213_run0 0 0 0 7 (156381920337462) false = box30328_0_gram213_left := by decide +kernel

private def box30328_0_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram213_run0 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram213_right : Option (Grid 12) := box30328_0_gram213_rightRows.map Grid.ofRows
private theorem box30328_0_gram213_right_eq : splitChild? row30328Orientation.signs box30328_0_gram213_run0 0 0 0 7 (156381920337462) true = box30328_0_gram213_right := by decide +kernel

private theorem box30328_0_gram214_run : box30328_0_gram213_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram213_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram213_left

private def box30328_0_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram213_left 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram214_left : Option (Grid 12) := box30328_0_gram214_leftRows.map Grid.ofRows
private theorem box30328_0_gram214_left_eq : splitChild? row30328Orientation.signs box30328_0_gram213_left 0 0 5 7 (-157600471973857) false = box30328_0_gram214_left := by decide +kernel

private def box30328_0_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram213_left 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram214_right : Option (Grid 12) := box30328_0_gram214_rightRows.map Grid.ofRows
private theorem box30328_0_gram214_right_eq : splitChild? row30328Orientation.signs box30328_0_gram213_left 0 0 5 7 (-157600471973857) true = box30328_0_gram214_right := by decide +kernel

private def box30328_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram214_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram215_run0 : Option (Grid 12) := box30328_0_gram215_run0Rows.map Grid.ofRows
private theorem box30328_0_gram215_run0_eq : (box30328_0_gram214_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram215_run0 := by decide +kernel

private theorem box30328_0_gram215_run : box30328_0_gram214_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram215_run0 :=
  box30328_0_gram215_run0_eq

def box30328_0_gram215 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram215_checked : box30328_0_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram215_run (by decide +kernel)

private def box30328_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram214_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_0_gram216_run0 : Option (Grid 12) := box30328_0_gram216_run0Rows.map Grid.ofRows
private theorem box30328_0_gram216_run0_eq : (box30328_0_gram214_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_0_gram216_run0 := by decide +kernel

private theorem box30328_0_gram216_run : box30328_0_gram214_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_0_gram216_run0 :=
  box30328_0_gram216_run0_eq

private def box30328_0_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram216_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram216_left : Option (Grid 12) := box30328_0_gram216_leftRows.map Grid.ofRows
private theorem box30328_0_gram216_left_eq : splitChild? row30328Orientation.signs box30328_0_gram216_run0 0 0 0 5 (180177260714721) false = box30328_0_gram216_left := by decide +kernel

private def box30328_0_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram216_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram216_right : Option (Grid 12) := box30328_0_gram216_rightRows.map Grid.ofRows
private theorem box30328_0_gram216_right_eq : splitChild? row30328Orientation.signs box30328_0_gram216_run0 0 0 0 5 (180177260714721) true = box30328_0_gram216_right := by decide +kernel

private def box30328_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram216_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_0_gram217_run0 : Option (Grid 12) := box30328_0_gram217_run0Rows.map Grid.ofRows
private theorem box30328_0_gram217_run0_eq : (box30328_0_gram216_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_0_gram217_run0 := by decide +kernel

private theorem box30328_0_gram217_run : box30328_0_gram216_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_0_gram217_run0 :=
  box30328_0_gram217_run0_eq

private def box30328_0_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram217_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram217_left : Option (Grid 12) := box30328_0_gram217_leftRows.map Grid.ofRows
private theorem box30328_0_gram217_left_eq : splitChild? row30328Orientation.signs box30328_0_gram217_run0 0 0 0 7 (132586579960203) false = box30328_0_gram217_left := by decide +kernel

private def box30328_0_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram217_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram217_right : Option (Grid 12) := box30328_0_gram217_rightRows.map Grid.ofRows
private theorem box30328_0_gram217_right_eq : splitChild? row30328Orientation.signs box30328_0_gram217_run0 0 0 0 7 (132586579960203) true = box30328_0_gram217_right := by decide +kernel

private def box30328_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram217_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_0_gram218_run0 : Option (Grid 12) := box30328_0_gram218_run0Rows.map Grid.ofRows
private theorem box30328_0_gram218_run0_eq : (box30328_0_gram217_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_0_gram218_run0 := by decide +kernel

private theorem box30328_0_gram218_run : box30328_0_gram217_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_0_gram218_run0 :=
  box30328_0_gram218_run0_eq

private def box30328_0_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram218_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram218_left : Option (Grid 12) := box30328_0_gram218_leftRows.map Grid.ofRows
private theorem box30328_0_gram218_left_eq : splitChild? row30328Orientation.signs box30328_0_gram218_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram218_left := by decide +kernel

private def box30328_0_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram218_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram218_right : Option (Grid 12) := box30328_0_gram218_rightRows.map Grid.ofRows
private theorem box30328_0_gram218_right_eq : splitChild? row30328Orientation.signs box30328_0_gram218_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram218_right := by decide +kernel

private def box30328_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram218_left.bind (run row30328Orientation.signs 32 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a37272a032a0531031707130a0b571a5a37231726072b052a1b0b2a072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a3723270))).map Grid.toRows)
private def box30328_0_gram219_run0 : Option (Grid 12) := box30328_0_gram219_run0Rows.map Grid.ofRows
private theorem box30328_0_gram219_run0_eq : (box30328_0_gram218_left.bind (run row30328Orientation.signs 32 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a37272a032a0531031707130a0b571a5a37231726072b052a1b0b2a072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a3723270)) = box30328_0_gram219_run0 := by decide +kernel

private def box30328_0_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram219_run0.bind (run row30328Orientation.signs 32 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a372))).map Grid.toRows)
private def box30328_0_gram219_run32 : Option (Grid 12) := box30328_0_gram219_run32Rows.map Grid.ofRows
private theorem box30328_0_gram219_run32_eq : (box30328_0_gram219_run0.bind (run row30328Orientation.signs 32 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a372)) = box30328_0_gram219_run32 := by decide +kernel

private def box30328_0_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram219_run32.bind (run row30328Orientation.signs 10 0x63b86587607386728732873063b882b686738052))).map Grid.toRows)
private def box30328_0_gram219_run64 : Option (Grid 12) := box30328_0_gram219_run64Rows.map Grid.ofRows
private theorem box30328_0_gram219_run64_eq : (box30328_0_gram219_run32.bind (run row30328Orientation.signs 10 0x63b86587607386728732873063b882b686738052)) = box30328_0_gram219_run64 := by decide +kernel

private theorem box30328_0_gram219_run : box30328_0_gram218_left.bind (run row30328Orientation.signs 74 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a37272a032a0531031707130a0b571a5a37231726072b052a1b0b2a072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a3723270) = box30328_0_gram219_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a37272a032a0531031707130a0b571a5a37231726072b052a1b0b2a072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a3723270 box30328_0_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a372 box30328_0_gram219_run32_eq (box30328_0_gram219_run64_eq))

private def box30328_0_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram219_run64 0 0 0 5 (168279590526091) false).map Grid.toRows)
private def box30328_0_gram219_left : Option (Grid 12) := box30328_0_gram219_leftRows.map Grid.ofRows
private theorem box30328_0_gram219_left_eq : splitChild? row30328Orientation.signs box30328_0_gram219_run64 0 0 0 5 (168279590526091) false = box30328_0_gram219_left := by decide +kernel

private def box30328_0_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram219_run64 0 0 0 5 (168279590526091) true).map Grid.toRows)
private def box30328_0_gram219_right : Option (Grid 12) := box30328_0_gram219_rightRows.map Grid.ofRows
private theorem box30328_0_gram219_right_eq : splitChild? row30328Orientation.signs box30328_0_gram219_run64 0 0 0 5 (168279590526091) true = box30328_0_gram219_right := by decide +kernel

private def box30328_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram219_left.bind (run row30328Orientation.signs 1 0x5062))).map Grid.toRows)
private def box30328_0_gram220_run0 : Option (Grid 12) := box30328_0_gram220_run0Rows.map Grid.ofRows
private theorem box30328_0_gram220_run0_eq : (box30328_0_gram219_left.bind (run row30328Orientation.signs 1 0x5062)) = box30328_0_gram220_run0 := by decide +kernel

private theorem box30328_0_gram220_run : box30328_0_gram219_left.bind (run row30328Orientation.signs 1 0x5062) = box30328_0_gram220_run0 :=
  box30328_0_gram220_run0_eq

def box30328_0_gram220 : Tree 12 := .close 1 0x5062
private theorem box30328_0_gram220_checked : box30328_0_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram220_run (by decide +kernel)

private def box30328_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram219_right.bind (run row30328Orientation.signs 2 0x60526532))).map Grid.toRows)
private def box30328_0_gram221_run0 : Option (Grid 12) := box30328_0_gram221_run0Rows.map Grid.ofRows
private theorem box30328_0_gram221_run0_eq : (box30328_0_gram219_right.bind (run row30328Orientation.signs 2 0x60526532)) = box30328_0_gram221_run0 := by decide +kernel

private theorem box30328_0_gram221_run : box30328_0_gram219_right.bind (run row30328Orientation.signs 2 0x60526532) = box30328_0_gram221_run0 :=
  box30328_0_gram221_run0_eq

def box30328_0_gram221 : Tree 12 := .close 2 0x60526532
private theorem box30328_0_gram221_checked : box30328_0_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram221_run (by decide +kernel)

def box30328_0_gram219 : Tree 12 := .split 74 0x63b86587607386728732873063b882b686738052873063b882b68673805263b882b686738253637232a063b88673b3a2a372637232a063b8a0b5867363b8b3a2a3726372b052b2a032a08670823080738753a37272a032a0531031707130a0b571a5a37231726072b052a1b0b2a072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a3723270 0 5 (168279590526091) box30328_0_gram220 box30328_0_gram221
private theorem box30328_0_gram219_checked : box30328_0_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram219_run box30328_0_gram219_left_eq box30328_0_gram219_right_eq box30328_0_gram220_checked box30328_0_gram221_checked

private def box30328_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram218_right.bind (run row30328Orientation.signs 32 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5a372a1723172b05272a032a086707130b2a7a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a3723270))).map Grid.toRows)
private def box30328_0_gram222_run0 : Option (Grid 12) := box30328_0_gram222_run0Rows.map Grid.ofRows
private theorem box30328_0_gram222_run0_eq : (box30328_0_gram218_right.bind (run row30328Orientation.signs 32 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5a372a1723172b05272a032a086707130b2a7a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a3723270)) = box30328_0_gram222_run0 := by decide +kernel

private def box30328_0_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram222_run0.bind (run row30328Orientation.signs 32 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5))).map Grid.toRows)
private def box30328_0_gram222_run32 : Option (Grid 12) := box30328_0_gram222_run32Rows.map Grid.ofRows
private theorem box30328_0_gram222_run32_eq : (box30328_0_gram222_run0.bind (run row30328Orientation.signs 32 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5)) = box30328_0_gram222_run32 := by decide +kernel

private def box30328_0_gram222_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram222_run32.bind (run row30328Orientation.signs 11 0x7653538263728532653232a06520531063b8a3b753b7))).map Grid.toRows)
private def box30328_0_gram222_run64 : Option (Grid 12) := box30328_0_gram222_run64Rows.map Grid.ofRows
private theorem box30328_0_gram222_run64_eq : (box30328_0_gram222_run32.bind (run row30328Orientation.signs 11 0x7653538263728532653232a06520531063b8a3b753b7)) = box30328_0_gram222_run64 := by decide +kernel

private theorem box30328_0_gram222_run : box30328_0_gram218_right.bind (run row30328Orientation.signs 75 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5a372a1723172b05272a032a086707130b2a7a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a3723270) = box30328_0_gram222_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5a372a1723172b05272a032a086707130b2a7a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a3723270 box30328_0_gram222_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5 box30328_0_gram222_run32_eq (box30328_0_gram222_run64_eq))

def box30328_0_gram222 : Tree 12 := .close 75 0x7653538263728532653232a06520531063b8a3b753b782b6a2b5b271a0518670317087307130b310b1a571a5a175b0738253b3a2a1723172b05280526052b27132a08250823071306520531053a782b672b5a0b571a5a372a1723172b05272a032a086707130b2a7a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a3723270
private theorem box30328_0_gram222_checked : box30328_0_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram222_run (by decide +kernel)

def box30328_0_gram218 : Tree 12 := .split 1 0x72a0 5 7 (-134414407414795) box30328_0_gram219 box30328_0_gram222
private theorem box30328_0_gram218_checked : box30328_0_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram218_run box30328_0_gram218_left_eq box30328_0_gram218_right_eq box30328_0_gram219_checked box30328_0_gram222_checked

private def box30328_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram217_right.bind (run row30328Orientation.signs 32 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230))).map Grid.toRows)
private def box30328_0_gram223_run0 : Option (Grid 12) := box30328_0_gram223_run0Rows.map Grid.ofRows
private theorem box30328_0_gram223_run0_eq : (box30328_0_gram217_right.bind (run row30328Orientation.signs 32 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230)) = box30328_0_gram223_run0 := by decide +kernel

private def box30328_0_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram223_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a172))).map Grid.toRows)
private def box30328_0_gram223_run32 : Option (Grid 12) := box30328_0_gram223_run32Rows.map Grid.ofRows
private theorem box30328_0_gram223_run32_eq : (box30328_0_gram223_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a172)) = box30328_0_gram223_run32 := by decide +kernel

private def box30328_0_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram223_run32.bind (run row30328Orientation.signs 24 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a853))).map Grid.toRows)
private def box30328_0_gram223_run64 : Option (Grid 12) := box30328_0_gram223_run64Rows.map Grid.ofRows
private theorem box30328_0_gram223_run64_eq : (box30328_0_gram223_run32.bind (run row30328Orientation.signs 24 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a853)) = box30328_0_gram223_run64 := by decide +kernel

private theorem box30328_0_gram223_run : box30328_0_gram217_right.bind (run row30328Orientation.signs 88 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230) = box30328_0_gram223_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230 box30328_0_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a172 box30328_0_gram223_run32_eq (box30328_0_gram223_run64_eq))

def box30328_0_gram223 : Tree 12 := .close 88 0x706360526532652063b8658360736572b35286a053a032a0a83063b8a853b3528052a05186a053a032a0a83082b6a8538253a672a3726372a1726072b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a082307130531071a5a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230
private theorem box30328_0_gram223_checked : box30328_0_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram223_run (by decide +kernel)

def box30328_0_gram217 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (132586579960203) box30328_0_gram218 box30328_0_gram223
private theorem box30328_0_gram217_checked : box30328_0_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram216_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram217_run box30328_0_gram217_left_eq box30328_0_gram217_right_eq box30328_0_gram218_checked box30328_0_gram223_checked

private def box30328_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram216_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_0_gram224_run0 : Option (Grid 12) := box30328_0_gram224_run0Rows.map Grid.ofRows
private theorem box30328_0_gram224_run0_eq : (box30328_0_gram216_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_0_gram224_run0 := by decide +kernel

private theorem box30328_0_gram224_run : box30328_0_gram216_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_0_gram224_run0 :=
  box30328_0_gram224_run0_eq

private def box30328_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram224_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram224_left : Option (Grid 12) := box30328_0_gram224_leftRows.map Grid.ofRows
private theorem box30328_0_gram224_left_eq : splitChild? row30328Orientation.signs box30328_0_gram224_run0 0 0 0 7 (132586579960203) false = box30328_0_gram224_left := by decide +kernel

private def box30328_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram224_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram224_right : Option (Grid 12) := box30328_0_gram224_rightRows.map Grid.ofRows
private theorem box30328_0_gram224_right_eq : splitChild? row30328Orientation.signs box30328_0_gram224_run0 0 0 0 7 (132586579960203) true = box30328_0_gram224_right := by decide +kernel

private def box30328_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram224_left.bind (run row30328Orientation.signs 27 0xa05171305310a853a17231707130531071a5a172317232a071a5a372a17232a0713071a531a2a372a13232a0a372607272a032a0a370))).map Grid.toRows)
private def box30328_0_gram225_run0 : Option (Grid 12) := box30328_0_gram225_run0Rows.map Grid.ofRows
private theorem box30328_0_gram225_run0_eq : (box30328_0_gram224_left.bind (run row30328Orientation.signs 27 0xa05171305310a853a17231707130531071a5a172317232a071a5a372a17232a0713071a531a2a372a13232a0a372607272a032a0a370)) = box30328_0_gram225_run0 := by decide +kernel

private theorem box30328_0_gram225_run : box30328_0_gram224_left.bind (run row30328Orientation.signs 27 0xa05171305310a853a17231707130531071a5a172317232a071a5a372a17232a0713071a531a2a372a13232a0a372607272a032a0a370) = box30328_0_gram225_run0 :=
  box30328_0_gram225_run0_eq

private def box30328_0_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram225_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram225_left : Option (Grid 12) := box30328_0_gram225_leftRows.map Grid.ofRows
private theorem box30328_0_gram225_left_eq : splitChild? row30328Orientation.signs box30328_0_gram225_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram225_left := by decide +kernel

private def box30328_0_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram225_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram225_right : Option (Grid 12) := box30328_0_gram225_rightRows.map Grid.ofRows
private theorem box30328_0_gram225_right_eq : splitChild? row30328Orientation.signs box30328_0_gram225_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram225_right := by decide +kernel

private def box30328_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram225_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram226_run0 : Option (Grid 12) := box30328_0_gram226_run0Rows.map Grid.ofRows
private theorem box30328_0_gram226_run0_eq : (box30328_0_gram225_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram226_run0 := by decide +kernel

private theorem box30328_0_gram226_run : box30328_0_gram225_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram226_run0 :=
  box30328_0_gram226_run0_eq

def box30328_0_gram226 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram226_checked : box30328_0_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram226_run (by decide +kernel)

private def box30328_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram225_right.bind (run row30328Orientation.signs 32 0x87628732763272a032a063b882b6a2b5a0b586738253b3a2a3726372b05287b0b2a082a072a032a0823063b8b3a7a2b572b5a0b5b0a5ba758675a87380738753a372b352b052b27172a032a06520))).map Grid.toRows)
private def box30328_0_gram227_run0 : Option (Grid 12) := box30328_0_gram227_run0Rows.map Grid.ofRows
private theorem box30328_0_gram227_run0_eq : (box30328_0_gram225_right.bind (run row30328Orientation.signs 32 0x87628732763272a032a063b882b6a2b5a0b586738253b3a2a3726372b05287b0b2a082a072a032a0823063b8b3a7a2b572b5a0b5b0a5ba758675a87380738753a372b352b052b27172a032a06520)) = box30328_0_gram227_run0 := by decide +kernel

private def box30328_0_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram227_run0.bind (run row30328Orientation.signs 7 0x87628732763272a032a063b882b6))).map Grid.toRows)
private def box30328_0_gram227_run32 : Option (Grid 12) := box30328_0_gram227_run32Rows.map Grid.ofRows
private theorem box30328_0_gram227_run32_eq : (box30328_0_gram227_run0.bind (run row30328Orientation.signs 7 0x87628732763272a032a063b882b6)) = box30328_0_gram227_run32 := by decide +kernel

private theorem box30328_0_gram227_run : box30328_0_gram225_right.bind (run row30328Orientation.signs 39 0x87628732763272a032a063b882b6a2b5a0b586738253b3a2a3726372b05287b0b2a082a072a032a0823063b8b3a7a2b572b5a0b5b0a5ba758675a87380738753a372b352b052b27172a032a06520) = box30328_0_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x87628732763272a032a063b882b6a2b5a0b586738253b3a2a3726372b05287b0b2a082a072a032a0823063b8b3a7a2b572b5a0b5b0a5ba758675a87380738753a372b352b052b27172a032a06520 box30328_0_gram227_run0_eq (box30328_0_gram227_run32_eq)

def box30328_0_gram227 : Tree 12 := .close 39 0x87628732763272a032a063b882b6a2b5a0b586738253b3a2a3726372b05287b0b2a082a072a032a0823063b8b3a7a2b572b5a0b5b0a5ba758675a87380738753a372b352b052b27172a032a06520
private theorem box30328_0_gram227_checked : box30328_0_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram227_run (by decide +kernel)

def box30328_0_gram225 : Tree 12 := .split 27 0xa05171305310a853a17231707130531071a5a172317232a071a5a372a17232a0713071a531a2a372a13232a0a372607272a032a0a370 5 7 (-134414407414795) box30328_0_gram226 box30328_0_gram227
private theorem box30328_0_gram225_checked : box30328_0_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram225_run box30328_0_gram225_left_eq box30328_0_gram225_right_eq box30328_0_gram226_checked box30328_0_gram227_checked

private def box30328_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram224_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram228_run0 : Option (Grid 12) := box30328_0_gram228_run0Rows.map Grid.ofRows
private theorem box30328_0_gram228_run0_eq : (box30328_0_gram224_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram228_run0 := by decide +kernel

private theorem box30328_0_gram228_run : box30328_0_gram224_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram228_run0 :=
  box30328_0_gram228_run0_eq

def box30328_0_gram228 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram228_checked : box30328_0_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram228_run (by decide +kernel)

def box30328_0_gram224 : Tree 12 := .split 2 0xa0522150 0 7 (132586579960203) box30328_0_gram225 box30328_0_gram228
private theorem box30328_0_gram224_checked : box30328_0_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram224_run box30328_0_gram224_left_eq box30328_0_gram224_right_eq box30328_0_gram225_checked box30328_0_gram228_checked

def box30328_0_gram216 : Tree 12 := .split 1 0xba75 0 5 (180177260714721) box30328_0_gram217 box30328_0_gram224
private theorem box30328_0_gram216_checked : box30328_0_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram216_run box30328_0_gram216_left_eq box30328_0_gram216_right_eq box30328_0_gram217_checked box30328_0_gram224_checked

def box30328_0_gram214 : Tree 12 := .split 0 0x0 5 7 (-157600471973857) box30328_0_gram215 box30328_0_gram216
private theorem box30328_0_gram214_checked : box30328_0_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram214_run box30328_0_gram214_left_eq box30328_0_gram214_right_eq box30328_0_gram215_checked box30328_0_gram216_checked

private def box30328_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram213_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram229_run0 : Option (Grid 12) := box30328_0_gram229_run0Rows.map Grid.ofRows
private theorem box30328_0_gram229_run0_eq : (box30328_0_gram213_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram229_run0 := by decide +kernel

private theorem box30328_0_gram229_run : box30328_0_gram213_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram229_run0 :=
  box30328_0_gram229_run0_eq

def box30328_0_gram229 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram229_checked : box30328_0_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram229_run (by decide +kernel)

def box30328_0_gram213 : Tree 12 := .split 1 0xa052 0 7 (156381920337462) box30328_0_gram214 box30328_0_gram229
theorem box30328_0_gram213_checked : box30328_0_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram213_run box30328_0_gram213_left_eq box30328_0_gram213_right_eq box30328_0_gram214_checked box30328_0_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

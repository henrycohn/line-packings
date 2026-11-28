module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram212_left.bind (run row17503Orientation.signs 2 0x91a887a1))).map Grid.toRows)
private def box17503_14_gram213_run0 : Option (Grid 11) := box17503_14_gram213_run0Rows.map Grid.ofRows
private theorem box17503_14_gram213_run0_eq : (box17503_14_gram212_left.bind (run row17503Orientation.signs 2 0x91a887a1)) = box17503_14_gram213_run0 := by decide +kernel

private theorem box17503_14_gram213_run : box17503_14_gram212_left.bind (run row17503Orientation.signs 2 0x91a887a1) = box17503_14_gram213_run0 :=
  box17503_14_gram213_run0_eq

private def box17503_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram213_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram213_left : Option (Grid 11) := box17503_14_gram213_leftRows.map Grid.ofRows
private theorem box17503_14_gram213_left_eq : splitChild? row17503Orientation.signs box17503_14_gram213_run0 0 0 1 8 (128795131357800) false = box17503_14_gram213_left := by decide +kernel

private def box17503_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram213_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram213_right : Option (Grid 11) := box17503_14_gram213_rightRows.map Grid.ofRows
private theorem box17503_14_gram213_right_eq : splitChild? row17503Orientation.signs box17503_14_gram213_run0 0 0 1 8 (128795131357800) true = box17503_14_gram213_right := by decide +kernel

private def box17503_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram213_left.bind (run row17503Orientation.signs 8 0x74834381a041a984908384a140818031))).map Grid.toRows)
private def box17503_14_gram214_run0 : Option (Grid 11) := box17503_14_gram214_run0Rows.map Grid.ofRows
private theorem box17503_14_gram214_run0_eq : (box17503_14_gram213_left.bind (run row17503Orientation.signs 8 0x74834381a041a984908384a140818031)) = box17503_14_gram214_run0 := by decide +kernel

private theorem box17503_14_gram214_run : box17503_14_gram213_left.bind (run row17503Orientation.signs 8 0x74834381a041a984908384a140818031) = box17503_14_gram214_run0 :=
  box17503_14_gram214_run0_eq

private def box17503_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram214_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram214_left : Option (Grid 11) := box17503_14_gram214_leftRows.map Grid.ofRows
private theorem box17503_14_gram214_left_eq : splitChild? row17503Orientation.signs box17503_14_gram214_run0 0 0 1 10 (89710961707705) false = box17503_14_gram214_left := by decide +kernel

private def box17503_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram214_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram214_right : Option (Grid 11) := box17503_14_gram214_rightRows.map Grid.ofRows
private theorem box17503_14_gram214_right_eq : splitChild? row17503Orientation.signs box17503_14_gram214_run0 0 0 1 10 (89710961707705) true = box17503_14_gram214_right := by decide +kernel

private def box17503_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram214_left.bind (run row17503Orientation.signs 2 0x97a1a041))).map Grid.toRows)
private def box17503_14_gram215_run0 : Option (Grid 11) := box17503_14_gram215_run0Rows.map Grid.ofRows
private theorem box17503_14_gram215_run0_eq : (box17503_14_gram214_left.bind (run row17503Orientation.signs 2 0x97a1a041)) = box17503_14_gram215_run0 := by decide +kernel

private theorem box17503_14_gram215_run : box17503_14_gram214_left.bind (run row17503Orientation.signs 2 0x97a1a041) = box17503_14_gram215_run0 :=
  box17503_14_gram215_run0_eq

private def box17503_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram215_run0 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram215_left : Option (Grid 11) := box17503_14_gram215_leftRows.map Grid.ofRows
private theorem box17503_14_gram215_left_eq : splitChild? row17503Orientation.signs box17503_14_gram215_run0 0 0 8 10 (-188337404563329) false = box17503_14_gram215_left := by decide +kernel

private def box17503_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram215_run0 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram215_right : Option (Grid 11) := box17503_14_gram215_rightRows.map Grid.ofRows
private theorem box17503_14_gram215_right_eq : splitChild? row17503Orientation.signs box17503_14_gram215_run0 0 0 8 10 (-188337404563329) true = box17503_14_gram215_right := by decide +kernel

private def box17503_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram215_left.bind (run row17503Orientation.signs 8 0xa852a27182407296429697a192a1428142a0218084a964a9a09821a0a980718387a190a1a081))).map Grid.toRows)
private def box17503_14_gram216_run0 : Option (Grid 11) := box17503_14_gram216_run0Rows.map Grid.ofRows
private theorem box17503_14_gram216_run0_eq : (box17503_14_gram215_left.bind (run row17503Orientation.signs 8 0xa852a27182407296429697a192a1428142a0218084a964a9a09821a0a980718387a190a1a081)) = box17503_14_gram216_run0 := by decide +kernel

private def box17503_14_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram216_run0.bind (run row17503Orientation.signs 8 0xa852a27182407296429697a192a1428142a0218084a9))).map Grid.toRows)
private def box17503_14_gram216_run8 : Option (Grid 11) := box17503_14_gram216_run8Rows.map Grid.ofRows
private theorem box17503_14_gram216_run8_eq : (box17503_14_gram216_run0.bind (run row17503Orientation.signs 8 0xa852a27182407296429697a192a1428142a0218084a9)) = box17503_14_gram216_run8 := by decide +kernel

private def box17503_14_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram216_run8.bind (run row17503Orientation.signs 3 0xa852a2718240))).map Grid.toRows)
private def box17503_14_gram216_run16 : Option (Grid 11) := box17503_14_gram216_run16Rows.map Grid.ofRows
private theorem box17503_14_gram216_run16_eq : (box17503_14_gram216_run8.bind (run row17503Orientation.signs 3 0xa852a2718240)) = box17503_14_gram216_run16 := by decide +kernel

private theorem box17503_14_gram216_run : box17503_14_gram215_left.bind (run row17503Orientation.signs 19 0xa852a27182407296429697a192a1428142a0218084a964a9a09821a0a980718387a190a1a081) = box17503_14_gram216_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a27182407296429697a192a1428142a0218084a964a9a09821a0a980718387a190a1a081 box17503_14_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27182407296429697a192a1428142a0218084a9 box17503_14_gram216_run8_eq (box17503_14_gram216_run16_eq))

def box17503_14_gram216 : Tree 11 := .close 19 0xa852a27182407296429697a192a1428142a0218084a964a9a09821a0a980718387a190a1a081
private theorem box17503_14_gram216_checked : box17503_14_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram216_run (by decide +kernel)

private def box17503_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram215_right.bind (run row17503Orientation.signs 8 0x518353a8a38564a953a8a385a98053a890a1a381a081))).map Grid.toRows)
private def box17503_14_gram217_run0 : Option (Grid 11) := box17503_14_gram217_run0Rows.map Grid.ofRows
private theorem box17503_14_gram217_run0_eq : (box17503_14_gram215_right.bind (run row17503Orientation.signs 8 0x518353a8a38564a953a8a385a98053a890a1a381a081)) = box17503_14_gram217_run0 := by decide +kernel

private def box17503_14_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram217_run0.bind (run row17503Orientation.signs 3 0x518353a8a385))).map Grid.toRows)
private def box17503_14_gram217_run8 : Option (Grid 11) := box17503_14_gram217_run8Rows.map Grid.ofRows
private theorem box17503_14_gram217_run8_eq : (box17503_14_gram217_run0.bind (run row17503Orientation.signs 3 0x518353a8a385)) = box17503_14_gram217_run8 := by decide +kernel

private theorem box17503_14_gram217_run : box17503_14_gram215_right.bind (run row17503Orientation.signs 11 0x518353a8a38564a953a8a385a98053a890a1a381a081) = box17503_14_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x518353a8a38564a953a8a385a98053a890a1a381a081 box17503_14_gram217_run0_eq (box17503_14_gram217_run8_eq)

private def box17503_14_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram217_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram217_left : Option (Grid 11) := box17503_14_gram217_leftRows.map Grid.ofRows
private theorem box17503_14_gram217_left_eq : splitChild? row17503Orientation.signs box17503_14_gram217_run8 0 0 1 8 (116816701597386) false = box17503_14_gram217_left := by decide +kernel

private def box17503_14_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram217_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram217_right : Option (Grid 11) := box17503_14_gram217_rightRows.map Grid.ofRows
private theorem box17503_14_gram217_right_eq : splitChild? row17503Orientation.signs box17503_14_gram217_run8 0 0 1 8 (116816701597386) true = box17503_14_gram217_right := by decide +kernel

private def box17503_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram217_left.bind (run row17503Orientation.signs 8 0xa852a271a2802180824072964296927682a5a28592a182a172a1a25142a0218051a8a08140818031))).map Grid.toRows)
private def box17503_14_gram218_run0 : Option (Grid 11) := box17503_14_gram218_run0Rows.map Grid.ofRows
private theorem box17503_14_gram218_run0_eq : (box17503_14_gram217_left.bind (run row17503Orientation.signs 8 0xa852a271a2802180824072964296927682a5a28592a182a172a1a25142a0218051a8a08140818031)) = box17503_14_gram218_run0 := by decide +kernel

private def box17503_14_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram218_run0.bind (run row17503Orientation.signs 8 0xa852a271a2802180824072964296927682a5a28592a182a1))).map Grid.toRows)
private def box17503_14_gram218_run8 : Option (Grid 11) := box17503_14_gram218_run8Rows.map Grid.ofRows
private theorem box17503_14_gram218_run8_eq : (box17503_14_gram218_run0.bind (run row17503Orientation.signs 8 0xa852a271a2802180824072964296927682a5a28592a182a1)) = box17503_14_gram218_run8 := by decide +kernel

private def box17503_14_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram218_run8.bind (run row17503Orientation.signs 4 0xa852a271a2802180))).map Grid.toRows)
private def box17503_14_gram218_run16 : Option (Grid 11) := box17503_14_gram218_run16Rows.map Grid.ofRows
private theorem box17503_14_gram218_run16_eq : (box17503_14_gram218_run8.bind (run row17503Orientation.signs 4 0xa852a271a2802180)) = box17503_14_gram218_run16 := by decide +kernel

private theorem box17503_14_gram218_run : box17503_14_gram217_left.bind (run row17503Orientation.signs 20 0xa852a271a2802180824072964296927682a5a28592a182a172a1a25142a0218051a8a08140818031) = box17503_14_gram218_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa852a271a2802180824072964296927682a5a28592a182a172a1a25142a0218051a8a08140818031 box17503_14_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a271a2802180824072964296927682a5a28592a182a1 box17503_14_gram218_run8_eq (box17503_14_gram218_run16_eq))

def box17503_14_gram218 : Tree 11 := .close 20 0xa852a271a2802180824072964296927682a5a28592a182a172a1a25142a0218051a8a08140818031
private theorem box17503_14_gram218_checked : box17503_14_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram217_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram218_run (by decide +kernel)

private def box17503_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram217_right.bind (run row17503Orientation.signs 8 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a021a091a851a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram219_run0 : Option (Grid 11) := box17503_14_gram219_run0Rows.map Grid.ofRows
private theorem box17503_14_gram219_run0_eq : (box17503_14_gram217_right.bind (run row17503Orientation.signs 8 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a021a091a851a8718387a184a1a0818031)) = box17503_14_gram219_run0 := by decide +kernel

private def box17503_14_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram219_run0.bind (run row17503Orientation.signs 8 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a0))).map Grid.toRows)
private def box17503_14_gram219_run8 : Option (Grid 11) := box17503_14_gram219_run8Rows.map Grid.ofRows
private theorem box17503_14_gram219_run8_eq : (box17503_14_gram219_run0.bind (run row17503Orientation.signs 8 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a0)) = box17503_14_gram219_run8 := by decide +kernel

private def box17503_14_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram219_run8.bind (run row17503Orientation.signs 8 0xa852a271a25121808240729642969276))).map Grid.toRows)
private def box17503_14_gram219_run16 : Option (Grid 11) := box17503_14_gram219_run16Rows.map Grid.ofRows
private theorem box17503_14_gram219_run16_eq : (box17503_14_gram219_run8.bind (run row17503Orientation.signs 8 0xa852a271a25121808240729642969276)) = box17503_14_gram219_run16 := by decide +kernel

private theorem box17503_14_gram219_run : box17503_14_gram217_right.bind (run row17503Orientation.signs 24 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a021a091a851a8718387a184a1a0818031) = box17503_14_gram219_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a021a091a851a8718387a184a1a0818031 box17503_14_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a0 box17503_14_gram219_run8_eq (box17503_14_gram219_run16_eq))

def box17503_14_gram219 : Tree 11 := .close 24 0xa852a271a2512180824072964296927682a597a192a172a142a14081a25142a021a091a851a8718387a184a1a0818031
private theorem box17503_14_gram219_checked : box17503_14_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram217_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram219_run (by decide +kernel)

def box17503_14_gram217 : Tree 11 := .split 11 0x518353a8a38564a953a8a385a98053a890a1a381a081 1 8 (116816701597386) box17503_14_gram218 box17503_14_gram219
private theorem box17503_14_gram217_checked : box17503_14_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram217_run box17503_14_gram217_left_eq box17503_14_gram217_right_eq box17503_14_gram218_checked box17503_14_gram219_checked

def box17503_14_gram215 : Tree 11 := .split 2 0x97a1a041 8 10 (-188337404563329) box17503_14_gram216 box17503_14_gram217
private theorem box17503_14_gram215_checked : box17503_14_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram215_run box17503_14_gram215_left_eq box17503_14_gram215_right_eq box17503_14_gram216_checked box17503_14_gram217_checked

private def box17503_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram214_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a190a191a4718387a1a081))).map Grid.toRows)
private def box17503_14_gram220_run0 : Option (Grid 11) := box17503_14_gram220_run0Rows.map Grid.ofRows
private theorem box17503_14_gram220_run0_eq : (box17503_14_gram214_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a190a191a4718387a1a081)) = box17503_14_gram220_run0 := by decide +kernel

private def box17503_14_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram220_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_14_gram220_run8 : Option (Grid 11) := box17503_14_gram220_run8Rows.map Grid.ofRows
private theorem box17503_14_gram220_run8_eq : (box17503_14_gram220_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_14_gram220_run8 := by decide +kernel

private theorem box17503_14_gram220_run : box17503_14_gram214_right.bind (run row17503Orientation.signs 10 0x619464a9a98097a174a190a191a4718387a1a081) = box17503_14_gram220_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a9a98097a174a190a191a4718387a1a081 box17503_14_gram220_run0_eq (box17503_14_gram220_run8_eq)

private def box17503_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram220_run8 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram220_left : Option (Grid 11) := box17503_14_gram220_leftRows.map Grid.ofRows
private theorem box17503_14_gram220_left_eq : splitChild? row17503Orientation.signs box17503_14_gram220_run8 0 0 8 10 (-188337404563329) false = box17503_14_gram220_left := by decide +kernel

private def box17503_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram220_run8 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram220_right : Option (Grid 11) := box17503_14_gram220_rightRows.map Grid.ofRows
private theorem box17503_14_gram220_right_eq : splitChild? row17503Orientation.signs box17503_14_gram220_run8 0 0 8 10 (-188337404563329) true = box17503_14_gram220_right := by decide +kernel

private def box17503_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram220_left.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a991a890a8a08487a184a190a1a081a980))).map Grid.toRows)
private def box17503_14_gram221_run0 : Option (Grid 11) := box17503_14_gram221_run0Rows.map Grid.ofRows
private theorem box17503_14_gram221_run0_eq : (box17503_14_gram220_left.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a991a890a8a08487a184a190a1a081a980)) = box17503_14_gram221_run0 := by decide +kernel

private def box17503_14_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram221_run0.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a9))).map Grid.toRows)
private def box17503_14_gram221_run8 : Option (Grid 11) := box17503_14_gram221_run8Rows.map Grid.ofRows
private theorem box17503_14_gram221_run8_eq : (box17503_14_gram221_run0.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a9)) = box17503_14_gram221_run8 := by decide +kernel

private def box17503_14_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram221_run8.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194))).map Grid.toRows)
private def box17503_14_gram221_run16 : Option (Grid 11) := box17503_14_gram221_run16Rows.map Grid.ofRows
private theorem box17503_14_gram221_run16_eq : (box17503_14_gram221_run8.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240729642966194)) = box17503_14_gram221_run16 := by decide +kernel

private def box17503_14_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram221_run16.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_14_gram221_run24 : Option (Grid 11) := box17503_14_gram221_run24Rows.map Grid.ofRows
private theorem box17503_14_gram221_run24_eq : (box17503_14_gram221_run16.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_14_gram221_run24 := by decide +kernel

private theorem box17503_14_gram221_run : box17503_14_gram220_left.bind (run row17503Orientation.signs 25 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a991a890a8a08487a184a190a1a081a980) = box17503_14_gram221_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a991a890a8a08487a184a190a1a081a980 box17503_14_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a9 box17503_14_gram221_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x82a5a285a271726121808240729642966194 box17503_14_gram221_run16_eq (box17503_14_gram221_run24_eq)))

def box17503_14_gram221 : Tree 11 := .close 25 0x82a5a285a271726121808240729642966194718392a042a021a0a98087a964a961a991a890a8a08487a184a190a1a081a980
private theorem box17503_14_gram221_checked : box17503_14_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram220_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram221_run (by decide +kernel)

private def box17503_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram220_right.bind (run row17503Orientation.signs 8 0x518342a021a053a882a5a38553a8a381))).map Grid.toRows)
private def box17503_14_gram222_run0 : Option (Grid 11) := box17503_14_gram222_run0Rows.map Grid.ofRows
private theorem box17503_14_gram222_run0_eq : (box17503_14_gram220_right.bind (run row17503Orientation.signs 8 0x518342a021a053a882a5a38553a8a381)) = box17503_14_gram222_run0 := by decide +kernel

private theorem box17503_14_gram222_run : box17503_14_gram220_right.bind (run row17503Orientation.signs 8 0x518342a021a053a882a5a38553a8a381) = box17503_14_gram222_run0 :=
  box17503_14_gram222_run0_eq

private def box17503_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram222_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram222_left : Option (Grid 11) := box17503_14_gram222_leftRows.map Grid.ofRows
private theorem box17503_14_gram222_left_eq : splitChild? row17503Orientation.signs box17503_14_gram222_run0 0 0 1 8 (116816701597386) false = box17503_14_gram222_left := by decide +kernel

private def box17503_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram222_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram222_right : Option (Grid 11) := box17503_14_gram222_rightRows.map Grid.ofRows
private theorem box17503_14_gram222_right_eq : splitChild? row17503Orientation.signs box17503_14_gram222_run0 0 0 1 8 (116816701597386) true = box17503_14_gram222_right := by decide +kernel

private def box17503_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram222_left.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a872964296518384a192a14281408180312180))).map Grid.toRows)
private def box17503_14_gram223_run0 : Option (Grid 11) := box17503_14_gram223_run0Rows.map Grid.ofRows
private theorem box17503_14_gram223_run0_eq : (box17503_14_gram222_left.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a872964296518384a192a14281408180312180)) = box17503_14_gram223_run0 := by decide +kernel

private def box17503_14_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram223_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a87296))).map Grid.toRows)
private def box17503_14_gram223_run8 : Option (Grid 11) := box17503_14_gram223_run8Rows.map Grid.ofRows
private theorem box17503_14_gram223_run8_eq : (box17503_14_gram223_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a87296)) = box17503_14_gram223_run8 := by decide +kernel

private def box17503_14_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram223_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762))).map Grid.toRows)
private def box17503_14_gram223_run16 : Option (Grid 11) := box17503_14_gram223_run16Rows.map Grid.ofRows
private theorem box17503_14_gram223_run16_eq : (box17503_14_gram223_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2859762)) = box17503_14_gram223_run16 := by decide +kernel

private def box17503_14_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram223_run16.bind (run row17503Orientation.signs 4 0x8642867187214280))).map Grid.toRows)
private def box17503_14_gram223_run24 : Option (Grid 11) := box17503_14_gram223_run24Rows.map Grid.ofRows
private theorem box17503_14_gram223_run24_eq : (box17503_14_gram223_run16.bind (run row17503Orientation.signs 4 0x8642867187214280)) = box17503_14_gram223_run24 := by decide +kernel

private theorem box17503_14_gram223_run : box17503_14_gram222_left.bind (run row17503Orientation.signs 28 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a872964296518384a192a14281408180312180) = box17503_14_gram223_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a872964296518384a192a14281408180312180 box17503_14_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a87296 box17503_14_gram223_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x86428671872142802180824084207296427682a5a2859762 box17503_14_gram223_run16_eq (box17503_14_gram223_run24_eq)))

def box17503_14_gram223 : Tree 11 := .close 28 0x86428671872142802180824084207296427682a5a2859762615292a172a1a2512180824051a872964296518384a192a14281408180312180
private theorem box17503_14_gram223_checked : box17503_14_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram223_run (by decide +kernel)

private def box17503_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram222_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a851a8718387a1a381a081908140818031))).map Grid.toRows)
private def box17503_14_gram224_run0 : Option (Grid 11) := box17503_14_gram224_run0Rows.map Grid.ofRows
private theorem box17503_14_gram224_run0_eq : (box17503_14_gram222_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a851a8718387a1a381a081908140818031)) = box17503_14_gram224_run0 := by decide +kernel

private def box17503_14_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram224_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a8))).map Grid.toRows)
private def box17503_14_gram224_run8 : Option (Grid 11) := box17503_14_gram224_run8Rows.map Grid.ofRows
private theorem box17503_14_gram224_run8_eq : (box17503_14_gram224_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a8)) = box17503_14_gram224_run8 := by decide +kernel

private def box17503_14_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram224_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a972965183))).map Grid.toRows)
private def box17503_14_gram224_run16 : Option (Grid 11) := box17503_14_gram224_run16Rows.map Grid.ofRows
private theorem box17503_14_gram224_run16_eq : (box17503_14_gram224_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182312180321064a972965183)) = box17503_14_gram224_run16 := by decide +kernel

private def box17503_14_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram224_run16.bind (run row17503Orientation.signs 4 0x8420427682a5a285))).map Grid.toRows)
private def box17503_14_gram224_run24 : Option (Grid 11) := box17503_14_gram224_run24Rows.map Grid.ofRows
private theorem box17503_14_gram224_run24_eq : (box17503_14_gram224_run16.bind (run row17503Orientation.signs 4 0x8420427682a5a285)) = box17503_14_gram224_run24 := by decide +kernel

private theorem box17503_14_gram224_run : box17503_14_gram222_right.bind (run row17503Orientation.signs 28 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a851a8718387a1a381a081908140818031) = box17503_14_gram224_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a851a8718387a1a381a081908140818031 box17503_14_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a8 box17503_14_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8420427682a5a285a271725182312180321064a972965183 box17503_14_gram224_run16_eq (box17503_14_gram224_run24_eq)))

def box17503_14_gram224 : Tree 11 := .close 28 0x8420427682a5a285a271725182312180321064a97296518397a175a174a192a142a021a0a98053a851a8718387a1a381a081908140818031
private theorem box17503_14_gram224_checked : box17503_14_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram224_run (by decide +kernel)

def box17503_14_gram222 : Tree 11 := .split 8 0x518342a021a053a882a5a38553a8a381 1 8 (116816701597386) box17503_14_gram223 box17503_14_gram224
private theorem box17503_14_gram222_checked : box17503_14_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram220_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram222_run box17503_14_gram222_left_eq box17503_14_gram222_right_eq box17503_14_gram223_checked box17503_14_gram224_checked

def box17503_14_gram220 : Tree 11 := .split 10 0x619464a9a98097a174a190a191a4718387a1a081 8 10 (-188337404563329) box17503_14_gram221 box17503_14_gram222
private theorem box17503_14_gram220_checked : box17503_14_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram214_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram220_run box17503_14_gram220_left_eq box17503_14_gram220_right_eq box17503_14_gram221_checked box17503_14_gram222_checked

def box17503_14_gram214 : Tree 11 := .split 8 0x74834381a041a984908384a140818031 1 10 (89710961707705) box17503_14_gram215 box17503_14_gram220
private theorem box17503_14_gram214_checked : box17503_14_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram214_run box17503_14_gram214_left_eq box17503_14_gram214_right_eq box17503_14_gram215_checked box17503_14_gram220_checked

private def box17503_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram213_right.bind (run row17503Orientation.signs 8 0x6194403164a9a39893814381a94191a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram225_run0 : Option (Grid 11) := box17503_14_gram225_run0Rows.map Grid.ofRows
private theorem box17503_14_gram225_run0_eq : (box17503_14_gram213_right.bind (run row17503Orientation.signs 8 0x6194403164a9a39893814381a94191a8718387a184a1a0818031)) = box17503_14_gram225_run0 := by decide +kernel

private def box17503_14_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram225_run0.bind (run row17503Orientation.signs 5 0x6194403164a9a3989381))).map Grid.toRows)
private def box17503_14_gram225_run8 : Option (Grid 11) := box17503_14_gram225_run8Rows.map Grid.ofRows
private theorem box17503_14_gram225_run8_eq : (box17503_14_gram225_run0.bind (run row17503Orientation.signs 5 0x6194403164a9a3989381)) = box17503_14_gram225_run8 := by decide +kernel

private theorem box17503_14_gram225_run : box17503_14_gram213_right.bind (run row17503Orientation.signs 13 0x6194403164a9a39893814381a94191a8718387a184a1a0818031) = box17503_14_gram225_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6194403164a9a39893814381a94191a8718387a184a1a0818031 box17503_14_gram225_run0_eq (box17503_14_gram225_run8_eq)

private def box17503_14_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram225_run8 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram225_left : Option (Grid 11) := box17503_14_gram225_leftRows.map Grid.ofRows
private theorem box17503_14_gram225_left_eq : splitChild? row17503Orientation.signs box17503_14_gram225_run8 0 0 1 10 (89710961707705) false = box17503_14_gram225_left := by decide +kernel

private def box17503_14_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram225_run8 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram225_right : Option (Grid 11) := box17503_14_gram225_rightRows.map Grid.ofRows
private theorem box17503_14_gram225_right_eq : splitChild? row17503Orientation.signs box17503_14_gram225_run8 0 0 1 10 (89710961707705) true = box17503_14_gram225_right := by decide +kernel

private def box17503_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram225_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041))).map Grid.toRows)
private def box17503_14_gram226_run0 : Option (Grid 11) := box17503_14_gram226_run0Rows.map Grid.ofRows
private theorem box17503_14_gram226_run0_eq : (box17503_14_gram225_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041)) = box17503_14_gram226_run0 := by decide +kernel

private def box17503_14_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram226_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a97296))).map Grid.toRows)
private def box17503_14_gram226_run8 : Option (Grid 11) := box17503_14_gram226_run8Rows.map Grid.ofRows
private theorem box17503_14_gram226_run8_eq : (box17503_14_gram226_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a97296)) = box17503_14_gram226_run8 := by decide +kernel

private def box17503_14_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram226_run8.bind (run row17503Orientation.signs 3 0xa852a2718271))).map Grid.toRows)
private def box17503_14_gram226_run16 : Option (Grid 11) := box17503_14_gram226_run16Rows.map Grid.ofRows
private theorem box17503_14_gram226_run16_eq : (box17503_14_gram226_run8.bind (run row17503Orientation.signs 3 0xa852a2718271)) = box17503_14_gram226_run16 := by decide +kernel

private theorem box17503_14_gram226_run : box17503_14_gram225_left.bind (run row17503Orientation.signs 19 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041) = box17503_14_gram226_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041 box17503_14_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27182717261218061a982a5a671a27161a97296 box17503_14_gram226_run8_eq (box17503_14_gram226_run16_eq))

def box17503_14_gram226 : Tree 11 := .close 19 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041
private theorem box17503_14_gram226_checked : box17503_14_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram226_run (by decide +kernel)

private def box17503_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram225_right.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4718397a187a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram227_run0 : Option (Grid 11) := box17503_14_gram227_run0Rows.map Grid.ofRows
private theorem box17503_14_gram227_run0_eq : (box17503_14_gram225_right.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4718397a187a184a140a1a081a941a031)) = box17503_14_gram227_run0 := by decide +kernel

private def box17503_14_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram227_run0.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4))).map Grid.toRows)
private def box17503_14_gram227_run8 : Option (Grid 11) := box17503_14_gram227_run8Rows.map Grid.ofRows
private theorem box17503_14_gram227_run8_eq : (box17503_14_gram227_run0.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4)) = box17503_14_gram227_run8 := by decide +kernel

private def box17503_14_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram227_run8.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a19381))).map Grid.toRows)
private def box17503_14_gram227_run16 : Option (Grid 11) := box17503_14_gram227_run16Rows.map Grid.ofRows
private theorem box17503_14_gram227_run16_eq : (box17503_14_gram227_run8.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a19381)) = box17503_14_gram227_run16 := by decide +kernel

private def box17503_14_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram227_run16.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031))).map Grid.toRows)
private def box17503_14_gram227_run24 : Option (Grid 11) := box17503_14_gram227_run24Rows.map Grid.ofRows
private theorem box17503_14_gram227_run24_eq : (box17503_14_gram227_run16.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031)) = box17503_14_gram227_run24 := by decide +kernel

private def box17503_14_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram227_run24.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a0))).map Grid.toRows)
private def box17503_14_gram227_run32 : Option (Grid 11) := box17503_14_gram227_run32Rows.map Grid.ofRows
private theorem box17503_14_gram227_run32_eq : (box17503_14_gram227_run24.bind (run row17503Orientation.signs 8 0x209892a682a5a2858243a671a271726142a0)) = box17503_14_gram227_run32 := by decide +kernel

private def box17503_14_gram227_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram227_run32.bind (run row17503Orientation.signs 1 0x2098))).map Grid.toRows)
private def box17503_14_gram227_run40 : Option (Grid 11) := box17503_14_gram227_run40Rows.map Grid.ofRows
private theorem box17503_14_gram227_run40_eq : (box17503_14_gram227_run32.bind (run row17503Orientation.signs 1 0x2098)) = box17503_14_gram227_run40 := by decide +kernel

private theorem box17503_14_gram227_run : box17503_14_gram225_right.bind (run row17503Orientation.signs 41 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4718397a187a184a140a1a081a941a031) = box17503_14_gram227_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4718397a187a184a140a1a081a941a031 box17503_14_gram227_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4 box17503_14_gram227_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a19381 box17503_14_gram227_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031 box17503_14_gram227_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x209892a682a5a2858243a671a271726142a0 box17503_14_gram227_run32_eq (box17503_14_gram227_run40_eq)))))

def box17503_14_gram227 : Tree 11 := .close 41 0x209892a682a5a2858243a671a271726142a021a061a94296718390a1a671a0319031321087a964a961a9a39897a192a193814381a671a94121a061a991a8a69791a4718397a187a184a140a1a081a941a031
private theorem box17503_14_gram227_checked : box17503_14_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram225_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram227_run (by decide +kernel)

def box17503_14_gram225 : Tree 11 := .split 13 0x6194403164a9a39893814381a94191a8718387a184a1a0818031 1 10 (89710961707705) box17503_14_gram226 box17503_14_gram227
private theorem box17503_14_gram225_checked : box17503_14_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram213_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram225_run box17503_14_gram225_left_eq box17503_14_gram225_right_eq box17503_14_gram226_checked box17503_14_gram227_checked

def box17503_14_gram213 : Tree 11 := .split 2 0x91a887a1 1 8 (128795131357800) box17503_14_gram214 box17503_14_gram225
theorem box17503_14_gram213_checked : box17503_14_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram212_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram213_run box17503_14_gram213_left_eq box17503_14_gram213_right_eq box17503_14_gram214_checked box17503_14_gram225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

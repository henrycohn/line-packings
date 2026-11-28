module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram196_right.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_11_gram212_run0 : Option (Grid 11) := box17503_11_gram212_run0Rows.map Grid.ofRows
private theorem box17503_11_gram212_run0_eq : (box17503_11_gram196_right.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram212_run0 := by decide +kernel

private theorem box17503_11_gram212_run : box17503_11_gram196_right.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_11_gram212_run0 :=
  box17503_11_gram212_run0_eq

private def box17503_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram212_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram212_left : Option (Grid 11) := box17503_11_gram212_leftRows.map Grid.ofRows
private theorem box17503_11_gram212_left_eq : splitChild? row17503Orientation.signs box17503_11_gram212_run0 0 0 1 8 (126722505192529) false = box17503_11_gram212_left := by decide +kernel

private def box17503_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram212_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram212_right : Option (Grid 11) := box17503_11_gram212_rightRows.map Grid.ofRows
private theorem box17503_11_gram212_right_eq : splitChild? row17503Orientation.signs box17503_11_gram212_run0 0 0 1 8 (126722505192529) true = box17503_11_gram212_right := by decide +kernel

private def box17503_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram212_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031))).map Grid.toRows)
private def box17503_11_gram213_run0 : Option (Grid 11) := box17503_11_gram213_run0Rows.map Grid.ofRows
private theorem box17503_11_gram213_run0_eq : (box17503_11_gram212_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031)) = box17503_11_gram213_run0 := by decide +kernel

private theorem box17503_11_gram213_run : box17503_11_gram212_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031) = box17503_11_gram213_run0 :=
  box17503_11_gram213_run0_eq

private def box17503_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram213_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram213_left : Option (Grid 11) := box17503_11_gram213_leftRows.map Grid.ofRows
private theorem box17503_11_gram213_left_eq : splitChild? row17503Orientation.signs box17503_11_gram213_run0 0 0 1 10 (87089276379343) false = box17503_11_gram213_left := by decide +kernel

private def box17503_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram213_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram213_right : Option (Grid 11) := box17503_11_gram213_rightRows.map Grid.ofRows
private theorem box17503_11_gram213_right_eq : splitChild? row17503Orientation.signs box17503_11_gram213_run0 0 0 1 10 (87089276379343) true = box17503_11_gram213_right := by decide +kernel

private def box17503_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram213_left.bind (run row17503Orientation.signs 3 0x518353a8a371))).map Grid.toRows)
private def box17503_11_gram214_run0 : Option (Grid 11) := box17503_11_gram214_run0Rows.map Grid.ofRows
private theorem box17503_11_gram214_run0_eq : (box17503_11_gram213_left.bind (run row17503Orientation.signs 3 0x518353a8a371)) = box17503_11_gram214_run0 := by decide +kernel

private theorem box17503_11_gram214_run : box17503_11_gram213_left.bind (run row17503Orientation.signs 3 0x518353a8a371) = box17503_11_gram214_run0 :=
  box17503_11_gram214_run0_eq

private def box17503_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram214_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram214_left : Option (Grid 11) := box17503_11_gram214_leftRows.map Grid.ofRows
private theorem box17503_11_gram214_left_eq : splitChild? row17503Orientation.signs box17503_11_gram214_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram214_left := by decide +kernel

private def box17503_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram214_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram214_right : Option (Grid 11) := box17503_11_gram214_rightRows.map Grid.ofRows
private theorem box17503_11_gram214_right_eq : splitChild? row17503Orientation.signs box17503_11_gram214_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram214_right := by decide +kernel

private def box17503_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram214_left.bind (run row17503Orientation.signs 7 0x918497a1a25184a0a98051a8a081))).map Grid.toRows)
private def box17503_11_gram215_run0 : Option (Grid 11) := box17503_11_gram215_run0Rows.map Grid.ofRows
private theorem box17503_11_gram215_run0_eq : (box17503_11_gram214_left.bind (run row17503Orientation.signs 7 0x918497a1a25184a0a98051a8a081)) = box17503_11_gram215_run0 := by decide +kernel

private theorem box17503_11_gram215_run : box17503_11_gram214_left.bind (run row17503Orientation.signs 7 0x918497a1a25184a0a98051a8a081) = box17503_11_gram215_run0 :=
  box17503_11_gram215_run0_eq

private def box17503_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram215_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram215_left : Option (Grid 11) := box17503_11_gram215_leftRows.map Grid.ofRows
private theorem box17503_11_gram215_left_eq : splitChild? row17503Orientation.signs box17503_11_gram215_run0 0 0 1 8 (114613570270901) false = box17503_11_gram215_left := by decide +kernel

private def box17503_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram215_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram215_right : Option (Grid 11) := box17503_11_gram215_rightRows.map Grid.ofRows
private theorem box17503_11_gram215_right_eq : splitChild? row17503Orientation.signs box17503_11_gram215_run0 0 0 1 8 (114613570270901) true = box17503_11_gram215_right := by decide +kernel

private def box17503_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram215_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28587a192a182a1a2512180))).map Grid.toRows)
private def box17503_11_gram216_run0 : Option (Grid 11) := box17503_11_gram216_run0Rows.map Grid.ofRows
private theorem box17503_11_gram216_run0_eq : (box17503_11_gram215_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28587a192a182a1a2512180)) = box17503_11_gram216_run0 := by decide +kernel

private def box17503_11_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram216_run0.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_11_gram216_run8 : Option (Grid 11) := box17503_11_gram216_run8Rows.map Grid.ofRows
private theorem box17503_11_gram216_run8_eq : (box17503_11_gram216_run0.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_11_gram216_run8 := by decide +kernel

private theorem box17503_11_gram216_run : box17503_11_gram215_left.bind (run row17503Orientation.signs 10 0x21a72187729682a5a28587a192a182a1a2512180) = box17503_11_gram216_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28587a192a182a1a2512180 box17503_11_gram216_run0_eq (box17503_11_gram216_run8_eq)

def box17503_11_gram216 : Tree 11 := .close 10 0x21a72187729682a5a28587a192a182a1a2512180
private theorem box17503_11_gram216_checked : box17503_11_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram216_run (by decide +kernel)

private def box17503_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram215_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a9802180215051a850a89184a0818031))).map Grid.toRows)
private def box17503_11_gram217_run0 : Option (Grid 11) := box17503_11_gram217_run0Rows.map Grid.ofRows
private theorem box17503_11_gram217_run0_eq : (box17503_11_gram215_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a9802180215051a850a89184a0818031)) = box17503_11_gram217_run0 := by decide +kernel

private def box17503_11_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram217_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0))).map Grid.toRows)
private def box17503_11_gram217_run8 : Option (Grid 11) := box17503_11_gram217_run8Rows.map Grid.ofRows
private theorem box17503_11_gram217_run8_eq : (box17503_11_gram217_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0)) = box17503_11_gram217_run8 := by decide +kernel

private theorem box17503_11_gram217_run : box17503_11_gram215_right.bind (run row17503Orientation.signs 16 0x21a772969276a28592a172a1a25182a0a9802180215051a850a89184a0818031) = box17503_11_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a772969276a28592a172a1a25182a0a9802180215051a850a89184a0818031 box17503_11_gram217_run0_eq (box17503_11_gram217_run8_eq)

def box17503_11_gram217 : Tree 11 := .close 16 0x21a772969276a28592a172a1a25182a0a9802180215051a850a89184a0818031
private theorem box17503_11_gram217_checked : box17503_11_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram217_run (by decide +kernel)

def box17503_11_gram215 : Tree 11 := .split 7 0x918497a1a25184a0a98051a8a081 1 8 (114613570270901) box17503_11_gram216 box17503_11_gram217
private theorem box17503_11_gram215_checked : box17503_11_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram215_run box17503_11_gram215_left_eq box17503_11_gram215_right_eq box17503_11_gram216_checked box17503_11_gram217_checked

private def box17503_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram214_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081a25151a850a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram218_run0 : Option (Grid 11) := box17503_11_gram218_run0Rows.map Grid.ofRows
private theorem box17503_11_gram218_run0_eq : (box17503_11_gram214_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081a25151a850a8718387a184a1a381a081)) = box17503_11_gram218_run0 := by decide +kernel

private def box17503_11_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram218_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081))).map Grid.toRows)
private def box17503_11_gram218_run8 : Option (Grid 11) := box17503_11_gram218_run8Rows.map Grid.ofRows
private theorem box17503_11_gram218_run8_eq : (box17503_11_gram218_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081)) = box17503_11_gram218_run8 := by decide +kernel

private def box17503_11_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram218_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a2519041))).map Grid.toRows)
private def box17503_11_gram218_run16 : Option (Grid 11) := box17503_11_gram218_run16Rows.map Grid.ofRows
private theorem box17503_11_gram218_run16_eq : (box17503_11_gram218_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a2519041)) = box17503_11_gram218_run16 := by decide +kernel

private def box17503_11_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram218_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1))).map Grid.toRows)
private def box17503_11_gram218_run24 : Option (Grid 11) := box17503_11_gram218_run24Rows.map Grid.ofRows
private theorem box17503_11_gram218_run24_eq : (box17503_11_gram218_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1)) = box17503_11_gram218_run24 := by decide +kernel

private def box17503_11_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram218_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298))).map Grid.toRows)
private def box17503_11_gram218_run32 : Option (Grid 11) := box17503_11_gram218_run32Rows.map Grid.ofRows
private theorem box17503_11_gram218_run32_eq : (box17503_11_gram218_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212130321021a932a84298)) = box17503_11_gram218_run32 := by decide +kernel

private def box17503_11_gram218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram218_run32.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_11_gram218_run40 : Option (Grid 11) := box17503_11_gram218_run40Rows.map Grid.ofRows
private theorem box17503_11_gram218_run40_eq : (box17503_11_gram218_run32.bind (run row17503Orientation.signs 1 0xa942)) = box17503_11_gram218_run40 := by decide +kernel

private theorem box17503_11_gram218_run : box17503_11_gram214_right.bind (run row17503Orientation.signs 41 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081a25151a850a8718387a184a1a381a081) = box17503_11_gram218_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081a25151a850a8718387a184a1a381a081 box17503_11_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081 box17503_11_gram218_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a2519041 box17503_11_gram218_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1 box17503_11_gram218_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a9212130321021a932a84298 box17503_11_gram218_run32_eq (box17503_11_gram218_run40_eq)))))

def box17503_11_gram218 : Tree 11 := .close 41 0xa94292a142a1a9212130321021a932a84298927682a572a5a28582a0a05297a182a1a251a98021509184908450a2a251904184a042a0215050a850a2a05275a14081a25151a850a8718387a184a1a381a081
private theorem box17503_11_gram218_checked : box17503_11_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram214_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram218_run (by decide +kernel)

def box17503_11_gram214 : Tree 11 := .split 3 0x518353a8a371 8 10 (-161947168607979) box17503_11_gram215 box17503_11_gram218
private theorem box17503_11_gram214_checked : box17503_11_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram213_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram214_run box17503_11_gram214_left_eq box17503_11_gram214_right_eq box17503_11_gram215_checked box17503_11_gram218_checked

private def box17503_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram213_right.bind (run row17503Orientation.signs 8 0x518353a8a3819041a31091a4918484a1a081a371))).map Grid.toRows)
private def box17503_11_gram219_run0 : Option (Grid 11) := box17503_11_gram219_run0Rows.map Grid.ofRows
private theorem box17503_11_gram219_run0_eq : (box17503_11_gram213_right.bind (run row17503Orientation.signs 8 0x518353a8a3819041a31091a4918484a1a081a371)) = box17503_11_gram219_run0 := by decide +kernel

private def box17503_11_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram219_run0.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_11_gram219_run8 : Option (Grid 11) := box17503_11_gram219_run8Rows.map Grid.ofRows
private theorem box17503_11_gram219_run8_eq : (box17503_11_gram219_run0.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_11_gram219_run8 := by decide +kernel

private theorem box17503_11_gram219_run : box17503_11_gram213_right.bind (run row17503Orientation.signs 10 0x518353a8a3819041a31091a4918484a1a081a371) = box17503_11_gram219_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x518353a8a3819041a31091a4918484a1a081a371 box17503_11_gram219_run0_eq (box17503_11_gram219_run8_eq)

private def box17503_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram219_run8 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram219_left : Option (Grid 11) := box17503_11_gram219_leftRows.map Grid.ofRows
private theorem box17503_11_gram219_left_eq : splitChild? row17503Orientation.signs box17503_11_gram219_run8 0 0 8 10 (-161947168607979) false = box17503_11_gram219_left := by decide +kernel

private def box17503_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram219_run8 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram219_right : Option (Grid 11) := box17503_11_gram219_rightRows.map Grid.ofRows
private theorem box17503_11_gram219_right_eq : splitChild? row17503Orientation.signs box17503_11_gram219_run8 0 0 8 10 (-161947168607979) true = box17503_11_gram219_right := by decide +kernel

private def box17503_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram219_left.bind (run row17503Orientation.signs 8 0x97a1a98095a851a8918484a190a1a081a980))).map Grid.toRows)
private def box17503_11_gram220_run0 : Option (Grid 11) := box17503_11_gram220_run0Rows.map Grid.ofRows
private theorem box17503_11_gram220_run0_eq : (box17503_11_gram219_left.bind (run row17503Orientation.signs 8 0x97a1a98095a851a8918484a190a1a081a980)) = box17503_11_gram220_run0 := by decide +kernel

private def box17503_11_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram220_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_11_gram220_run8 : Option (Grid 11) := box17503_11_gram220_run8Rows.map Grid.ofRows
private theorem box17503_11_gram220_run8_eq : (box17503_11_gram220_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_11_gram220_run8 := by decide +kernel

private theorem box17503_11_gram220_run : box17503_11_gram219_left.bind (run row17503Orientation.signs 9 0x97a1a98095a851a8918484a190a1a081a980) = box17503_11_gram220_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a1a98095a851a8918484a190a1a081a980 box17503_11_gram220_run0_eq (box17503_11_gram220_run8_eq)

private def box17503_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram220_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram220_left : Option (Grid 11) := box17503_11_gram220_leftRows.map Grid.ofRows
private theorem box17503_11_gram220_left_eq : splitChild? row17503Orientation.signs box17503_11_gram220_run8 0 0 1 8 (114613570270901) false = box17503_11_gram220_left := by decide +kernel

private def box17503_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram220_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram220_right : Option (Grid 11) := box17503_11_gram220_rightRows.map Grid.ofRows
private theorem box17503_11_gram220_right_eq : splitChild? row17503Orientation.signs box17503_11_gram220_run8 0 0 1 8 (114613570270901) true = box17503_11_gram220_right := by decide +kernel

private def box17503_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram220_left.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a021a0a280729682a5a28592a182a1a0814081a25180312180))).map Grid.toRows)
private def box17503_11_gram221_run0 : Option (Grid 11) := box17503_11_gram221_run0Rows.map Grid.ofRows
private theorem box17503_11_gram221_run0_eq : (box17503_11_gram220_left.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a021a0a280729682a5a28592a182a1a0814081a25180312180)) = box17503_11_gram221_run0 := by decide +kernel

private def box17503_11_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram221_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a021a0a280729682a5))).map Grid.toRows)
private def box17503_11_gram221_run8 : Option (Grid 11) := box17503_11_gram221_run8Rows.map Grid.ofRows
private theorem box17503_11_gram221_run8_eq : (box17503_11_gram221_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a021a0a280729682a5)) = box17503_11_gram221_run8 := by decide +kernel

private def box17503_11_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram221_run8.bind (run row17503Orientation.signs 3 0x806486926082))).map Grid.toRows)
private def box17503_11_gram221_run16 : Option (Grid 11) := box17503_11_gram221_run16Rows.map Grid.ofRows
private theorem box17503_11_gram221_run16_eq : (box17503_11_gram221_run8.bind (run row17503Orientation.signs 3 0x806486926082)) = box17503_11_gram221_run16 := by decide +kernel

private theorem box17503_11_gram221_run : box17503_11_gram220_left.bind (run row17503Orientation.signs 19 0x806486926082607292a172a182a021a0a280729682a5a28592a182a1a0814081a25180312180) = box17503_11_gram221_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x806486926082607292a172a182a021a0a280729682a5a28592a182a1a0814081a25180312180 box17503_11_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x806486926082607292a172a182a021a0a280729682a5 box17503_11_gram221_run8_eq (box17503_11_gram221_run16_eq))

def box17503_11_gram221 : Tree 11 := .close 19 0x806486926082607292a172a182a021a0a280729682a5a28592a182a1a0814081a25180312180
private theorem box17503_11_gram221_checked : box17503_11_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram220_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram221_run (by decide +kernel)

private def box17503_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram220_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a851a850a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram222_run0 : Option (Grid 11) := box17503_11_gram222_run0Rows.map Grid.ofRows
private theorem box17503_11_gram222_run0_eq : (box17503_11_gram220_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a851a850a8918484a1a381a08190818031)) = box17503_11_gram222_run0 := by decide +kernel

private def box17503_11_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram222_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a8))).map Grid.toRows)
private def box17503_11_gram222_run8 : Option (Grid 11) := box17503_11_gram222_run8Rows.map Grid.ofRows
private theorem box17503_11_gram222_run8_eq : (box17503_11_gram222_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a8)) = box17503_11_gram222_run8 := by decide +kernel

private def box17503_11_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram222_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a1))).map Grid.toRows)
private def box17503_11_gram222_run16 : Option (Grid 11) := box17503_11_gram222_run16Rows.map Grid.ofRows
private theorem box17503_11_gram222_run16_eq : (box17503_11_gram222_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a1)) = box17503_11_gram222_run16 := by decide +kernel

private def box17503_11_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram222_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a271872121803210))).map Grid.toRows)
private def box17503_11_gram222_run24 : Option (Grid 11) := box17503_11_gram222_run24Rows.map Grid.ofRows
private theorem box17503_11_gram222_run24_eq : (box17503_11_gram222_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a172a13281a271872121803210)) = box17503_11_gram222_run24 := by decide +kernel

private def box17503_11_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram222_run24.bind (run row17503Orientation.signs 6 0x217661947183645391a26592))).map Grid.toRows)
private def box17503_11_gram222_run32 : Option (Grid 11) := box17503_11_gram222_run32Rows.map Grid.ofRows
private theorem box17503_11_gram222_run32_eq : (box17503_11_gram222_run24.bind (run row17503Orientation.signs 6 0x217661947183645391a26592)) = box17503_11_gram222_run32 := by decide +kernel

private theorem box17503_11_gram222_run : box17503_11_gram220_right.bind (run row17503Orientation.signs 38 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a851a850a8918484a1a381a08190818031) = box17503_11_gram222_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a851a850a8918484a1a381a08190818031 box17503_11_gram222_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a8 box17503_11_gram222_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a1 box17503_11_gram222_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947183645391a26592637292a172a13281a271872121803210 box17503_11_gram222_run24_eq (box17503_11_gram222_run32_eq))))

def box17503_11_gram222 : Tree 11 := .close 38 0x217661947183645391a26592637292a172a13281a2718721218032107296927682a5a285954354a192a172a193814381a25182a0a9802180215053a851a850a8918484a1a381a08190818031
private theorem box17503_11_gram222_checked : box17503_11_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram220_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram222_run (by decide +kernel)

def box17503_11_gram220 : Tree 11 := .split 9 0x97a1a98095a851a8918484a190a1a081a980 1 8 (114613570270901) box17503_11_gram221 box17503_11_gram222
private theorem box17503_11_gram220_checked : box17503_11_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram219_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram220_run box17503_11_gram220_left_eq box17503_11_gram220_right_eq box17503_11_gram221_checked box17503_11_gram222_checked

private def box17503_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram219_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a082a575a14081a25151a884a1a081))).map Grid.toRows)
private def box17503_11_gram223_run0 : Option (Grid 11) := box17503_11_gram223_run0Rows.map Grid.ofRows
private theorem box17503_11_gram223_run0_eq : (box17503_11_gram219_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a082a575a14081a25151a884a1a081)) = box17503_11_gram223_run0 := by decide +kernel

private def box17503_11_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram223_run0.bind (run row17503Orientation.signs 7 0x97a1a98090a1a980918490849041))).map Grid.toRows)
private def box17503_11_gram223_run8 : Option (Grid 11) := box17503_11_gram223_run8Rows.map Grid.ofRows
private theorem box17503_11_gram223_run8_eq : (box17503_11_gram223_run0.bind (run row17503Orientation.signs 7 0x97a1a98090a1a980918490849041)) = box17503_11_gram223_run8 := by decide +kernel

private theorem box17503_11_gram223_run : box17503_11_gram219_right.bind (run row17503Orientation.signs 15 0x97a1a98090a1a98091849084904184a082a575a14081a25151a884a1a081) = box17503_11_gram223_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x97a1a98090a1a98091849084904184a082a575a14081a25151a884a1a081 box17503_11_gram223_run0_eq (box17503_11_gram223_run8_eq)

private def box17503_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram223_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram223_left : Option (Grid 11) := box17503_11_gram223_leftRows.map Grid.ofRows
private theorem box17503_11_gram223_left_eq : splitChild? row17503Orientation.signs box17503_11_gram223_run8 0 0 1 8 (114613570270901) false = box17503_11_gram223_left := by decide +kernel

private def box17503_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram223_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram223_right : Option (Grid 11) := box17503_11_gram223_rightRows.map Grid.ofRows
private theorem box17503_11_gram223_right_eq : splitChild? row17503Orientation.signs box17503_11_gram223_run8 0 0 1 8 (114613570270901) true = box17503_11_gram223_right := by decide +kernel

private def box17503_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram223_left.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a2859184a08284a182a1a25180312180))).map Grid.toRows)
private def box17503_11_gram224_run0 : Option (Grid 11) := box17503_11_gram224_run0Rows.map Grid.ofRows
private theorem box17503_11_gram224_run0_eq : (box17503_11_gram223_left.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a2859184a08284a182a1a25180312180)) = box17503_11_gram224_run0 := by decide +kernel

private def box17503_11_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram224_run0.bind (run row17503Orientation.signs 4 0xa21021a9927672a5))).map Grid.toRows)
private def box17503_11_gram224_run8 : Option (Grid 11) := box17503_11_gram224_run8Rows.map Grid.ofRows
private theorem box17503_11_gram224_run8_eq : (box17503_11_gram224_run0.bind (run row17503Orientation.signs 4 0xa21021a9927672a5)) = box17503_11_gram224_run8 := by decide +kernel

private theorem box17503_11_gram224_run : box17503_11_gram223_left.bind (run row17503Orientation.signs 12 0xa21021a9927672a5a2859184a08284a182a1a25180312180) = box17503_11_gram224_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927672a5a2859184a08284a182a1a25180312180 box17503_11_gram224_run0_eq (box17503_11_gram224_run8_eq)

def box17503_11_gram224 : Tree 11 := .close 12 0xa21021a9927672a5a2859184a08284a182a1a25180312180
private theorem box17503_11_gram224_checked : box17503_11_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram223_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram224_run (by decide +kernel)

private def box17503_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram223_right.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980218051a8918484a190a1a08140818031))).map Grid.toRows)
private def box17503_11_gram225_run0 : Option (Grid 11) := box17503_11_gram225_run0Rows.map Grid.ofRows
private theorem box17503_11_gram225_run0_eq : (box17503_11_gram223_right.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980218051a8918484a190a1a08140818031)) = box17503_11_gram225_run0 := by decide +kernel

private def box17503_11_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram225_run0.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980))).map Grid.toRows)
private def box17503_11_gram225_run8 : Option (Grid 11) := box17503_11_gram225_run8Rows.map Grid.ofRows
private theorem box17503_11_gram225_run8_eq : (box17503_11_gram225_run0.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980)) = box17503_11_gram225_run8 := by decide +kernel

private def box17503_11_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram225_run8.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285))).map Grid.toRows)
private def box17503_11_gram225_run16 : Option (Grid 11) := box17503_11_gram225_run16Rows.map Grid.ofRows
private theorem box17503_11_gram225_run16_eq : (box17503_11_gram225_run8.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285)) = box17503_11_gram225_run16 := by decide +kernel

private theorem box17503_11_gram225_run : box17503_11_gram223_right.bind (run row17503Orientation.signs 24 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980218051a8918484a190a1a08140818031) = box17503_11_gram225_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980218051a8918484a190a1a08140818031 box17503_11_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980 box17503_11_gram225_run8_eq (box17503_11_gram225_run16_eq))

def box17503_11_gram225 : Tree 11 := .close 24 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a980218051a8918484a190a1a08140818031
private theorem box17503_11_gram225_checked : box17503_11_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram223_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram225_run (by decide +kernel)

def box17503_11_gram223 : Tree 11 := .split 15 0x97a1a98090a1a98091849084904184a082a575a14081a25151a884a1a081 1 8 (114613570270901) box17503_11_gram224 box17503_11_gram225
private theorem box17503_11_gram223_checked : box17503_11_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram219_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram223_run box17503_11_gram223_left_eq box17503_11_gram223_right_eq box17503_11_gram224_checked box17503_11_gram225_checked

def box17503_11_gram219 : Tree 11 := .split 10 0x518353a8a3819041a31091a4918484a1a081a371 8 10 (-161947168607979) box17503_11_gram220 box17503_11_gram223
private theorem box17503_11_gram219_checked : box17503_11_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram213_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram219_run box17503_11_gram219_left_eq box17503_11_gram219_right_eq box17503_11_gram220_checked box17503_11_gram223_checked

def box17503_11_gram213 : Tree 11 := .split 5 0xa041904175a840818031 1 10 (87089276379343) box17503_11_gram214 box17503_11_gram219
private theorem box17503_11_gram213_checked : box17503_11_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram212_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram213_run box17503_11_gram213_left_eq box17503_11_gram213_right_eq box17503_11_gram214_checked box17503_11_gram219_checked

private def box17503_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram212_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram226_run0 : Option (Grid 11) := box17503_11_gram226_run0Rows.map Grid.ofRows
private theorem box17503_11_gram226_run0_eq : (box17503_11_gram212_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram226_run0 := by decide +kernel

private theorem box17503_11_gram226_run : box17503_11_gram212_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram226_run0 :=
  box17503_11_gram226_run0_eq

private def box17503_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram226_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram226_left : Option (Grid 11) := box17503_11_gram226_leftRows.map Grid.ofRows
private theorem box17503_11_gram226_left_eq : splitChild? row17503Orientation.signs box17503_11_gram226_run0 0 0 1 10 (87089276379343) false = box17503_11_gram226_left := by decide +kernel

private def box17503_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram226_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram226_right : Option (Grid 11) := box17503_11_gram226_rightRows.map Grid.ofRows
private theorem box17503_11_gram226_right_eq : splitChild? row17503Orientation.signs box17503_11_gram226_run0 0 0 1 10 (87089276379343) true = box17503_11_gram226_right := by decide +kernel

private def box17503_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram226_left.bind (run row17503Orientation.signs 6 0xa34190839381438184a1a371))).map Grid.toRows)
private def box17503_11_gram227_run0 : Option (Grid 11) := box17503_11_gram227_run0Rows.map Grid.ofRows
private theorem box17503_11_gram227_run0_eq : (box17503_11_gram226_left.bind (run row17503Orientation.signs 6 0xa34190839381438184a1a371)) = box17503_11_gram227_run0 := by decide +kernel

private theorem box17503_11_gram227_run : box17503_11_gram226_left.bind (run row17503Orientation.signs 6 0xa34190839381438184a1a371) = box17503_11_gram227_run0 :=
  box17503_11_gram227_run0_eq

private def box17503_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram227_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram227_left : Option (Grid 11) := box17503_11_gram227_leftRows.map Grid.ofRows
private theorem box17503_11_gram227_left_eq : splitChild? row17503Orientation.signs box17503_11_gram227_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram227_left := by decide +kernel

private def box17503_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram227_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram227_right : Option (Grid 11) := box17503_11_gram227_rightRows.map Grid.ofRows
private theorem box17503_11_gram227_right_eq : splitChild? row17503Orientation.signs box17503_11_gram227_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram227_right := by decide +kernel

private def box17503_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram227_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a8438191a884a1a981a381a081))).map Grid.toRows)
private def box17503_11_gram228_run0 : Option (Grid 11) := box17503_11_gram228_run0Rows.map Grid.ofRows
private theorem box17503_11_gram228_run0_eq : (box17503_11_gram227_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a8438191a884a1a981a381a081)) = box17503_11_gram228_run0 := by decide +kernel

private def box17503_11_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram228_run0.bind (run row17503Orientation.signs 2 0x90a1a041))).map Grid.toRows)
private def box17503_11_gram228_run8 : Option (Grid 11) := box17503_11_gram228_run8Rows.map Grid.ofRows
private theorem box17503_11_gram228_run8_eq : (box17503_11_gram228_run0.bind (run row17503Orientation.signs 2 0x90a1a041)) = box17503_11_gram228_run8 := by decide +kernel

private theorem box17503_11_gram228_run : box17503_11_gram227_left.bind (run row17503Orientation.signs 10 0x90a1a041403153a8438191a884a1a981a381a081) = box17503_11_gram228_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a041403153a8438191a884a1a981a381a081 box17503_11_gram228_run0_eq (box17503_11_gram228_run8_eq)

private def box17503_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram228_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram228_left : Option (Grid 11) := box17503_11_gram228_leftRows.map Grid.ofRows
private theorem box17503_11_gram228_left_eq : splitChild? row17503Orientation.signs box17503_11_gram228_run8 0 0 1 8 (138831440114157) false = box17503_11_gram228_left := by decide +kernel

private def box17503_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram228_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram228_right : Option (Grid 11) := box17503_11_gram228_rightRows.map Grid.ofRows
private theorem box17503_11_gram228_right_eq : splitChild? row17503Orientation.signs box17503_11_gram228_run8 0 0 1 8 (138831440114157) true = box17503_11_gram228_right := by decide +kernel

private def box17503_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram228_left.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a98051a87183518387a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram229_run0 : Option (Grid 11) := box17503_11_gram229_run0Rows.map Grid.ofRows
private theorem box17503_11_gram229_run0_eq : (box17503_11_gram228_left.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a98051a87183518387a1a381a08190818031)) = box17503_11_gram229_run0 := by decide +kernel

private def box17503_11_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram229_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a980))).map Grid.toRows)
private def box17503_11_gram229_run8 : Option (Grid 11) := box17503_11_gram229_run8Rows.map Grid.ofRows
private theorem box17503_11_gram229_run8_eq : (box17503_11_gram229_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a980)) = box17503_11_gram229_run8 := by decide +kernel

private def box17503_11_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram229_run8.bind (run row17503Orientation.signs 7 0x802182a0a2802130a210321021a9))).map Grid.toRows)
private def box17503_11_gram229_run16 : Option (Grid 11) := box17503_11_gram229_run16Rows.map Grid.ofRows
private theorem box17503_11_gram229_run16_eq : (box17503_11_gram229_run8.bind (run row17503Orientation.signs 7 0x802182a0a2802130a210321021a9)) = box17503_11_gram229_run16 := by decide +kernel

private theorem box17503_11_gram229_run : box17503_11_gram228_left.bind (run row17503Orientation.signs 23 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a98051a87183518387a1a381a08190818031) = box17503_11_gram229_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a98051a87183518387a1a381a08190818031 box17503_11_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a980 box17503_11_gram229_run8_eq (box17503_11_gram229_run16_eq))

def box17503_11_gram229 : Tree 11 := .close 23 0x802182a0a2802130a210321021a932a8927682a597a172a1a25121a0a98051a87183518387a1a381a08190818031
private theorem box17503_11_gram229_checked : box17503_11_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram229_run (by decide +kernel)

private def box17503_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram228_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0a98091a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_11_gram230_run0 : Option (Grid 11) := box17503_11_gram230_run0Rows.map Grid.ofRows
private theorem box17503_11_gram230_run0_eq : (box17503_11_gram228_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0a98091a8718387a184a1a08190818031)) = box17503_11_gram230_run0 := by decide +kernel

private def box17503_11_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram230_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0))).map Grid.toRows)
private def box17503_11_gram230_run8 : Option (Grid 11) := box17503_11_gram230_run8Rows.map Grid.ofRows
private theorem box17503_11_gram230_run8_eq : (box17503_11_gram230_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0)) = box17503_11_gram230_run8 := by decide +kernel

private def box17503_11_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram230_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341))).map Grid.toRows)
private def box17503_11_gram230_run16 : Option (Grid 11) := box17503_11_gram230_run16Rows.map Grid.ofRows
private theorem box17503_11_gram230_run16_eq : (box17503_11_gram230_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a381a271a341)) = box17503_11_gram230_run16 := by decide +kernel

private def box17503_11_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram230_run16.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_11_gram230_run24 : Option (Grid 11) := box17503_11_gram230_run24Rows.map Grid.ofRows
private theorem box17503_11_gram230_run24_eq : (box17503_11_gram230_run16.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_11_gram230_run24 := by decide +kernel

private theorem box17503_11_gram230_run : box17503_11_gram228_right.bind (run row17503Orientation.signs 26 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0a98091a8718387a184a1a08190818031) = box17503_11_gram230_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0a98091a8718387a184a1a08190818031 box17503_11_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0 box17503_11_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a821a7729682a5a28592a1a381a271a341 box17503_11_gram230_run16_eq (box17503_11_gram230_run24_eq)))

def box17503_11_gram230 : Tree 11 := .close 26 0x321032a821a7729682a5a28592a1a381a271a341823121803210729697a192a1438121a0a98091a8718387a184a1a08190818031
private theorem box17503_11_gram230_checked : box17503_11_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram230_run (by decide +kernel)

def box17503_11_gram228 : Tree 11 := .split 10 0x90a1a041403153a8438191a884a1a981a381a081 1 8 (138831440114157) box17503_11_gram229 box17503_11_gram230
private theorem box17503_11_gram228_checked : box17503_11_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram228_run box17503_11_gram228_left_eq box17503_11_gram228_right_eq box17503_11_gram229_checked box17503_11_gram230_checked

private def box17503_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram227_right.bind (run row17503Orientation.signs 7 0x518390839381a03153a89184a381))).map Grid.toRows)
private def box17503_11_gram231_run0 : Option (Grid 11) := box17503_11_gram231_run0Rows.map Grid.ofRows
private theorem box17503_11_gram231_run0_eq : (box17503_11_gram227_right.bind (run row17503Orientation.signs 7 0x518390839381a03153a89184a381)) = box17503_11_gram231_run0 := by decide +kernel

private theorem box17503_11_gram231_run : box17503_11_gram227_right.bind (run row17503Orientation.signs 7 0x518390839381a03153a89184a381) = box17503_11_gram231_run0 :=
  box17503_11_gram231_run0_eq

private def box17503_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram231_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram231_left : Option (Grid 11) := box17503_11_gram231_leftRows.map Grid.ofRows
private theorem box17503_11_gram231_left_eq : splitChild? row17503Orientation.signs box17503_11_gram231_run0 0 0 1 8 (138831440114157) false = box17503_11_gram231_left := by decide +kernel

private def box17503_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram231_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram231_right : Option (Grid 11) := box17503_11_gram231_rightRows.map Grid.ofRows
private theorem box17503_11_gram231_right_eq : splitChild? row17503Orientation.signs box17503_11_gram231_run0 0 0 1 8 (138831440114157) true = box17503_11_gram231_right := by decide +kernel

private def box17503_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram231_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram232_run0 : Option (Grid 11) := box17503_11_gram232_run0Rows.map Grid.ofRows
private theorem box17503_11_gram232_run0_eq : (box17503_11_gram231_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a890a1a981a0818031)) = box17503_11_gram232_run0 := by decide +kernel

private def box17503_11_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram232_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a980))).map Grid.toRows)
private def box17503_11_gram232_run8 : Option (Grid 11) := box17503_11_gram232_run8Rows.map Grid.ofRows
private theorem box17503_11_gram232_run8_eq : (box17503_11_gram232_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a980)) = box17503_11_gram232_run8 := by decide +kernel

private theorem box17503_11_gram232_run : box17503_11_gram231_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a182a1a251a9802180215051a850a890a1a981a0818031) = box17503_11_gram232_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a182a1a251a9802180215051a850a890a1a981a0818031 box17503_11_gram232_run0_eq (box17503_11_gram232_run8_eq)

def box17503_11_gram232 : Tree 11 := .close 16 0x21a77296a28597a192a182a1a251a9802180215051a850a890a1a981a0818031
private theorem box17503_11_gram232_checked : box17503_11_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram231_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram232_run (by decide +kernel)

private def box17503_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram231_right.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a850a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram233_run0 : Option (Grid 11) := box17503_11_gram233_run0Rows.map Grid.ofRows
private theorem box17503_11_gram233_run0_eq : (box17503_11_gram231_right.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a850a8918484a190a1a981a381a0818031)) = box17503_11_gram233_run0 := by decide +kernel

private def box17503_11_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram233_run0.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a8))).map Grid.toRows)
private def box17503_11_gram233_run8 : Option (Grid 11) := box17503_11_gram233_run8Rows.map Grid.ofRows
private theorem box17503_11_gram233_run8_eq : (box17503_11_gram233_run0.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a8)) = box17503_11_gram233_run8 := by decide +kernel

private def box17503_11_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram233_run8.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a1))).map Grid.toRows)
private def box17503_11_gram233_run16 : Option (Grid 11) := box17503_11_gram233_run16Rows.map Grid.ofRows
private theorem box17503_11_gram233_run16_eq : (box17503_11_gram233_run8.bind (run row17503Orientation.signs 8 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a1)) = box17503_11_gram233_run16 := by decide +kernel

private def box17503_11_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram233_run16.bind (run row17503Orientation.signs 6 0x52a1a291a251a9802130a920))).map Grid.toRows)
private def box17503_11_gram233_run24 : Option (Grid 11) := box17503_11_gram233_run24Rows.map Grid.ofRows
private theorem box17503_11_gram233_run24_eq : (box17503_11_gram233_run16.bind (run row17503Orientation.signs 6 0x52a1a291a251a9802130a920)) = box17503_11_gram233_run24 := by decide +kernel

private theorem box17503_11_gram233_run : box17503_11_gram231_right.bind (run row17503Orientation.signs 30 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a850a8918484a190a1a981a381a0818031) = box17503_11_gram233_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a850a8918484a190a1a981a381a0818031 box17503_11_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a8 box17503_11_gram233_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a1 box17503_11_gram233_run16_eq (box17503_11_gram233_run24_eq)))

def box17503_11_gram233 : Tree 11 := .close 30 0x52a1a291a251a9802130a9205120321021a932a8927682a5a28597a192a172a19081a25182a021a0a98051a850a8918484a190a1a981a381a0818031
private theorem box17503_11_gram233_checked : box17503_11_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram233_run (by decide +kernel)

def box17503_11_gram231 : Tree 11 := .split 7 0x518390839381a03153a89184a381 1 8 (138831440114157) box17503_11_gram232 box17503_11_gram233
private theorem box17503_11_gram231_checked : box17503_11_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram231_run box17503_11_gram231_left_eq box17503_11_gram231_right_eq box17503_11_gram232_checked box17503_11_gram233_checked

def box17503_11_gram227 : Tree 11 := .split 6 0xa34190839381438184a1a371 8 10 (-161947168607979) box17503_11_gram228 box17503_11_gram231
private theorem box17503_11_gram227_checked : box17503_11_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram226_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram227_run box17503_11_gram227_left_eq box17503_11_gram227_right_eq box17503_11_gram228_checked box17503_11_gram231_checked

private def box17503_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram226_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1))).map Grid.toRows)
private def box17503_11_gram234_run0 : Option (Grid 11) := box17503_11_gram234_run0Rows.map Grid.ofRows
private theorem box17503_11_gram234_run0_eq : (box17503_11_gram226_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1)) = box17503_11_gram234_run0 := by decide +kernel

private theorem box17503_11_gram234_run : box17503_11_gram226_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1) = box17503_11_gram234_run0 :=
  box17503_11_gram234_run0_eq

private def box17503_11_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram234_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram234_left : Option (Grid 11) := box17503_11_gram234_leftRows.map Grid.ofRows
private theorem box17503_11_gram234_left_eq : splitChild? row17503Orientation.signs box17503_11_gram234_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram234_left := by decide +kernel

private def box17503_11_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram234_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram234_right : Option (Grid 11) := box17503_11_gram234_rightRows.map Grid.ofRows
private theorem box17503_11_gram234_right_eq : splitChild? row17503Orientation.signs box17503_11_gram234_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram234_right := by decide +kernel

private def box17503_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram234_left.bind (run row17503Orientation.signs 8 0x53a8a385a04140314381a37175a853a891a8718387a184a190a1a981a081))).map Grid.toRows)
private def box17503_11_gram235_run0 : Option (Grid 11) := box17503_11_gram235_run0Rows.map Grid.ofRows
private theorem box17503_11_gram235_run0_eq : (box17503_11_gram234_left.bind (run row17503Orientation.signs 8 0x53a8a385a04140314381a37175a853a891a8718387a184a190a1a981a081)) = box17503_11_gram235_run0 := by decide +kernel

private def box17503_11_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram235_run0.bind (run row17503Orientation.signs 7 0x53a8a385a04140314381a37175a8))).map Grid.toRows)
private def box17503_11_gram235_run8 : Option (Grid 11) := box17503_11_gram235_run8Rows.map Grid.ofRows
private theorem box17503_11_gram235_run8_eq : (box17503_11_gram235_run0.bind (run row17503Orientation.signs 7 0x53a8a385a04140314381a37175a8)) = box17503_11_gram235_run8 := by decide +kernel

private theorem box17503_11_gram235_run : box17503_11_gram234_left.bind (run row17503Orientation.signs 15 0x53a8a385a04140314381a37175a853a891a8718387a184a190a1a981a081) = box17503_11_gram235_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a8a385a04140314381a37175a853a891a8718387a184a190a1a981a081 box17503_11_gram235_run0_eq (box17503_11_gram235_run8_eq)

private def box17503_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram235_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram235_left : Option (Grid 11) := box17503_11_gram235_leftRows.map Grid.ofRows
private theorem box17503_11_gram235_left_eq : splitChild? row17503Orientation.signs box17503_11_gram235_run8 0 0 1 8 (138831440114157) false = box17503_11_gram235_left := by decide +kernel

private def box17503_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram235_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram235_right : Option (Grid 11) := box17503_11_gram235_rightRows.map Grid.ofRows
private theorem box17503_11_gram235_right_eq : splitChild? row17503Orientation.signs box17503_11_gram235_run8 0 0 1 8 (138831440114157) true = box17503_11_gram235_right := by decide +kernel

private def box17503_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram235_left.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0a98051a8518384a1a081908140818031))).map Grid.toRows)
private def box17503_11_gram236_run0 : Option (Grid 11) := box17503_11_gram236_run0Rows.map Grid.ofRows
private theorem box17503_11_gram236_run0_eq : (box17503_11_gram235_left.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0a98051a8518384a1a081908140818031)) = box17503_11_gram236_run0 := by decide +kernel

private def box17503_11_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram236_run0.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0))).map Grid.toRows)
private def box17503_11_gram236_run8 : Option (Grid 11) := box17503_11_gram236_run8Rows.map Grid.ofRows
private theorem box17503_11_gram236_run8_eq : (box17503_11_gram236_run0.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0)) = box17503_11_gram236_run8 := by decide +kernel

private def box17503_11_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram236_run8.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a98021805120))).map Grid.toRows)
private def box17503_11_gram236_run16 : Option (Grid 11) := box17503_11_gram236_run16Rows.map Grid.ofRows
private theorem box17503_11_gram236_run16_eq : (box17503_11_gram236_run8.bind (run row17503Orientation.signs 8 0xa2858243a271321072964296927692a142a1a251725142a0a98021805120)) = box17503_11_gram236_run16 := by decide +kernel

private def box17503_11_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram236_run16.bind (run row17503Orientation.signs 7 0xa2858243a2713210729642969276))).map Grid.toRows)
private def box17503_11_gram236_run24 : Option (Grid 11) := box17503_11_gram236_run24Rows.map Grid.ofRows
private theorem box17503_11_gram236_run24_eq : (box17503_11_gram236_run16.bind (run row17503Orientation.signs 7 0xa2858243a2713210729642969276)) = box17503_11_gram236_run24 := by decide +kernel

private theorem box17503_11_gram236_run : box17503_11_gram235_left.bind (run row17503Orientation.signs 31 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0a98051a8518384a1a081908140818031) = box17503_11_gram236_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0a98051a8518384a1a081908140818031 box17503_11_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0 box17503_11_gram236_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa2858243a271321072964296927692a142a1a251725142a0a98021805120 box17503_11_gram236_run16_eq (box17503_11_gram236_run24_eq)))

def box17503_11_gram236 : Tree 11 := .close 31 0xa2858243a271321072964296927692a142a1a251725142a0a9802180512064a950a897a175a14381a081a04121a0a98051a8518384a1a081908140818031
private theorem box17503_11_gram236_checked : box17503_11_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram236_run (by decide +kernel)

private def box17503_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram235_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a121a0a98091a8718387a1a08190818031))).map Grid.toRows)
private def box17503_11_gram237_run0 : Option (Grid 11) := box17503_11_gram237_run0Rows.map Grid.ofRows
private theorem box17503_11_gram237_run0_eq : (box17503_11_gram235_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a121a0a98091a8718387a1a08190818031)) = box17503_11_gram237_run0 := by decide +kernel

private def box17503_11_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram237_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a1))).map Grid.toRows)
private def box17503_11_gram237_run8 : Option (Grid 11) := box17503_11_gram237_run8Rows.map Grid.ofRows
private theorem box17503_11_gram237_run8_eq : (box17503_11_gram237_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a1)) = box17503_11_gram237_run8 := by decide +kernel

private def box17503_11_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram237_run8.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a28592a1))).map Grid.toRows)
private def box17503_11_gram237_run16 : Option (Grid 11) := box17503_11_gram237_run16Rows.map Grid.ofRows
private theorem box17503_11_gram237_run16_eq : (box17503_11_gram237_run8.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a28592a1)) = box17503_11_gram237_run16 := by decide +kernel

private theorem box17503_11_gram237_run : box17503_11_gram235_right.bind (run row17503Orientation.signs 23 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a121a0a98091a8718387a1a08190818031) = box17503_11_gram237_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a121a0a98091a8718387a1a08190818031 box17503_11_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a1 box17503_11_gram237_run8_eq (box17503_11_gram237_run16_eq))

def box17503_11_gram237 : Tree 11 := .close 23 0x21a721877296927682a5a28592a1a271823121803210729697a192a172a121a0a98091a8718387a1a08190818031
private theorem box17503_11_gram237_checked : box17503_11_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram237_run (by decide +kernel)

def box17503_11_gram235 : Tree 11 := .split 15 0x53a8a385a04140314381a37175a853a891a8718387a184a190a1a981a081 1 8 (138831440114157) box17503_11_gram236 box17503_11_gram237
private theorem box17503_11_gram235_checked : box17503_11_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram235_run box17503_11_gram235_left_eq box17503_11_gram235_right_eq box17503_11_gram236_checked box17503_11_gram237_checked

private def box17503_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram234_right.bind (run row17503Orientation.signs 5 0x53a8a385a94153a8a381))).map Grid.toRows)
private def box17503_11_gram238_run0 : Option (Grid 11) := box17503_11_gram238_run0Rows.map Grid.ofRows
private theorem box17503_11_gram238_run0_eq : (box17503_11_gram234_right.bind (run row17503Orientation.signs 5 0x53a8a385a94153a8a381)) = box17503_11_gram238_run0 := by decide +kernel

private theorem box17503_11_gram238_run : box17503_11_gram234_right.bind (run row17503Orientation.signs 5 0x53a8a385a94153a8a381) = box17503_11_gram238_run0 :=
  box17503_11_gram238_run0_eq

private def box17503_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram238_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram238_left : Option (Grid 11) := box17503_11_gram238_leftRows.map Grid.ofRows
private theorem box17503_11_gram238_left_eq : splitChild? row17503Orientation.signs box17503_11_gram238_run0 0 0 1 8 (138831440114157) false = box17503_11_gram238_left := by decide +kernel

private def box17503_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram238_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram238_right : Option (Grid 11) := box17503_11_gram238_rightRows.map Grid.ofRows
private theorem box17503_11_gram238_right_eq : splitChild? row17503Orientation.signs box17503_11_gram238_run0 0 0 1 8 (138831440114157) true = box17503_11_gram238_right := by decide +kernel

private def box17503_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram238_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a850a8518384a190a1a381a08140818031))).map Grid.toRows)
private def box17503_11_gram239_run0 : Option (Grid 11) := box17503_11_gram239_run0Rows.map Grid.ofRows
private theorem box17503_11_gram239_run0_eq : (box17503_11_gram238_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a850a8518384a190a1a381a08140818031)) = box17503_11_gram239_run0 := by decide +kernel

private def box17503_11_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram239_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a8))).map Grid.toRows)
private def box17503_11_gram239_run8 : Option (Grid 11) := box17503_11_gram239_run8Rows.map Grid.ofRows
private theorem box17503_11_gram239_run8_eq : (box17503_11_gram239_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a8)) = box17503_11_gram239_run8 := by decide +kernel

private def box17503_11_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram239_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081))).map Grid.toRows)
private def box17503_11_gram239_run16 : Option (Grid 11) := box17503_11_gram239_run16Rows.map Grid.ofRows
private theorem box17503_11_gram239_run16_eq : (box17503_11_gram239_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081)) = box17503_11_gram239_run16 := by decide +kernel

private def box17503_11_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram239_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a2859543))).map Grid.toRows)
private def box17503_11_gram239_run24 : Option (Grid 11) := box17503_11_gram239_run24Rows.map Grid.ofRows
private theorem box17503_11_gram239_run24_eq : (box17503_11_gram239_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a2859543)) = box17503_11_gram239_run24 := by decide +kernel

private def box17503_11_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram239_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a9804280))).map Grid.toRows)
private def box17503_11_gram239_run32 : Option (Grid 11) := box17503_11_gram239_run32Rows.map Grid.ofRows
private theorem box17503_11_gram239_run32_eq : (box17503_11_gram239_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a1a9804280)) = box17503_11_gram239_run32 := by decide +kernel

private def box17503_11_gram239_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram239_run32.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_11_gram239_run40 : Option (Grid 11) := box17503_11_gram239_run40Rows.map Grid.ofRows
private theorem box17503_11_gram239_run40_eq : (box17503_11_gram239_run32.bind (run row17503Orientation.signs 1 0x4296)) = box17503_11_gram239_run40 := by decide +kernel

private theorem box17503_11_gram239_run : box17503_11_gram238_left.bind (run row17503Orientation.signs 41 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a850a8518384a190a1a381a08140818031) = box17503_11_gram239_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a850a8518384a190a1a381a08140818031 box17503_11_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a8 box17503_11_gram239_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081 box17503_11_gram239_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a2859543 box17503_11_gram239_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927664536592637292a172a1a9804280 box17503_11_gram239_run32_eq (box17503_11_gram239_run40_eq)))))

def box17503_11_gram239 : Tree 11 := .close 41 0x4296927664536592637292a172a1a98042802130321032a87296927682a5a285954397a154a192a172a142a1438190814081a25182a042a0a9802180215053a851a850a8518384a190a1a381a08140818031
private theorem box17503_11_gram239_checked : box17503_11_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram239_run (by decide +kernel)

private def box17503_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram238_right.bind (run row17503Orientation.signs 8 0x75a1518353a8a381a341438175a87483718387a184a18031))).map Grid.toRows)
private def box17503_11_gram240_run0 : Option (Grid 11) := box17503_11_gram240_run0Rows.map Grid.ofRows
private theorem box17503_11_gram240_run0_eq : (box17503_11_gram238_right.bind (run row17503Orientation.signs 8 0x75a1518353a8a381a341438175a87483718387a184a18031)) = box17503_11_gram240_run0 := by decide +kernel

private def box17503_11_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram240_run0.bind (run row17503Orientation.signs 4 0x75a1518353a8a381))).map Grid.toRows)
private def box17503_11_gram240_run8 : Option (Grid 11) := box17503_11_gram240_run8Rows.map Grid.ofRows
private theorem box17503_11_gram240_run8_eq : (box17503_11_gram240_run0.bind (run row17503Orientation.signs 4 0x75a1518353a8a381)) = box17503_11_gram240_run8 := by decide +kernel

private theorem box17503_11_gram240_run : box17503_11_gram238_right.bind (run row17503Orientation.signs 12 0x75a1518353a8a381a341438175a87483718387a184a18031) = box17503_11_gram240_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x75a1518353a8a381a341438175a87483718387a184a18031 box17503_11_gram240_run0_eq (box17503_11_gram240_run8_eq)

private def box17503_11_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram240_run8 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram240_left : Option (Grid 11) := box17503_11_gram240_leftRows.map Grid.ofRows
private theorem box17503_11_gram240_left_eq : splitChild? row17503Orientation.signs box17503_11_gram240_run8 0 0 1 10 (93327434065063) false = box17503_11_gram240_left := by decide +kernel

private def box17503_11_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram240_run8 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram240_right : Option (Grid 11) := box17503_11_gram240_rightRows.map Grid.ofRows
private theorem box17503_11_gram240_right_eq : splitChild? row17503Orientation.signs box17503_11_gram240_run8 0 0 1 10 (93327434065063) true = box17503_11_gram240_right := by decide +kernel

private def box17503_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram240_left.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a021a0a98051a887a390a1a381a081a041))).map Grid.toRows)
private def box17503_11_gram241_run0 : Option (Grid 11) := box17503_11_gram241_run0Rows.map Grid.ofRows
private theorem box17503_11_gram241_run0_eq : (box17503_11_gram240_left.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a021a0a98051a887a390a1a381a081a041)) = box17503_11_gram241_run0 := by decide +kernel

private def box17503_11_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram241_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a0))).map Grid.toRows)
private def box17503_11_gram241_run8 : Option (Grid 11) := box17503_11_gram241_run8Rows.map Grid.ofRows
private theorem box17503_11_gram241_run8_eq : (box17503_11_gram241_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a0)) = box17503_11_gram241_run8 := by decide +kernel

private def box17503_11_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram241_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_11_gram241_run16 : Option (Grid 11) := box17503_11_gram241_run16Rows.map Grid.ofRows
private theorem box17503_11_gram241_run16_eq : (box17503_11_gram241_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_11_gram241_run16 := by decide +kernel

private theorem box17503_11_gram241_run : box17503_11_gram240_left.bind (run row17503Orientation.signs 17 0x21a77296a285718397a187a192a1a25182a021a0a98051a887a390a1a381a081a041) = box17503_11_gram241_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285718397a187a192a1a25182a021a0a98051a887a390a1a381a081a041 box17503_11_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285718397a187a192a1a25182a0 box17503_11_gram241_run8_eq (box17503_11_gram241_run16_eq))

def box17503_11_gram241 : Tree 11 := .close 17 0x21a77296a285718397a187a192a1a25182a021a0a98051a887a390a1a381a081a041
private theorem box17503_11_gram241_checked : box17503_11_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram240_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram241_run (by decide +kernel)

private def box17503_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram240_right.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a49184718387a184a174a140a1a081a031))).map Grid.toRows)
private def box17503_11_gram242_run0 : Option (Grid 11) := box17503_11_gram242_run0Rows.map Grid.ofRows
private theorem box17503_11_gram242_run0_eq : (box17503_11_gram240_right.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a49184718387a184a174a140a1a081a031)) = box17503_11_gram242_run0 := by decide +kernel

private def box17503_11_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram242_run0.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a4))).map Grid.toRows)
private def box17503_11_gram242_run8 : Option (Grid 11) := box17503_11_gram242_run8Rows.map Grid.ofRows
private theorem box17503_11_gram242_run8_eq : (box17503_11_gram242_run0.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a4)) = box17503_11_gram242_run8 := by decide +kernel

private def box17503_11_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram242_run8.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251))).map Grid.toRows)
private def box17503_11_gram242_run16 : Option (Grid 11) := box17503_11_gram242_run16Rows.map Grid.ofRows
private theorem box17503_11_gram242_run16_eq : (box17503_11_gram242_run8.bind (run row17503Orientation.signs 8 0xa271a2512180824051a872964296927697a192a1a2517251)) = box17503_11_gram242_run16 := by decide +kernel

private def box17503_11_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram242_run16.bind (run row17503Orientation.signs 4 0xa271a25121808240))).map Grid.toRows)
private def box17503_11_gram242_run24 : Option (Grid 11) := box17503_11_gram242_run24Rows.map Grid.ofRows
private theorem box17503_11_gram242_run24_eq : (box17503_11_gram242_run16.bind (run row17503Orientation.signs 4 0xa271a25121808240)) = box17503_11_gram242_run24 := by decide +kernel

private theorem box17503_11_gram242_run : box17503_11_gram240_right.bind (run row17503Orientation.signs 28 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a49184718387a184a174a140a1a081a031) = box17503_11_gram242_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a49184718387a184a174a140a1a081a031 box17503_11_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a4 box17503_11_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa271a2512180824051a872964296927697a192a1a2517251 box17503_11_gram242_run16_eq (box17503_11_gram242_run24_eq)))

def box17503_11_gram242 : Tree 11 := .close 28 0xa271a2512180824051a872964296927697a192a1a2517251a94142a021a0512051a850a864a791a49184718387a184a174a140a1a081a031
private theorem box17503_11_gram242_checked : box17503_11_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram240_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram242_run (by decide +kernel)

def box17503_11_gram240 : Tree 11 := .split 12 0x75a1518353a8a381a341438175a87483718387a184a18031 1 10 (93327434065063) box17503_11_gram241 box17503_11_gram242
private theorem box17503_11_gram240_checked : box17503_11_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram238_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram240_run box17503_11_gram240_left_eq box17503_11_gram240_right_eq box17503_11_gram241_checked box17503_11_gram242_checked

def box17503_11_gram238 : Tree 11 := .split 5 0x53a8a385a94153a8a381 1 8 (138831440114157) box17503_11_gram239 box17503_11_gram240
private theorem box17503_11_gram238_checked : box17503_11_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram238_run box17503_11_gram238_left_eq box17503_11_gram238_right_eq box17503_11_gram239_checked box17503_11_gram240_checked

def box17503_11_gram234 : Tree 11 := .split 8 0xa041403190839381438191a891a484a1 8 10 (-161947168607979) box17503_11_gram235 box17503_11_gram238
private theorem box17503_11_gram234_checked : box17503_11_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram234_run box17503_11_gram234_left_eq box17503_11_gram234_right_eq box17503_11_gram235_checked box17503_11_gram238_checked

def box17503_11_gram226 : Tree 11 := .split 1 0x8031 1 10 (87089276379343) box17503_11_gram227 box17503_11_gram234
private theorem box17503_11_gram226_checked : box17503_11_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram226_run box17503_11_gram226_left_eq box17503_11_gram226_right_eq box17503_11_gram227_checked box17503_11_gram234_checked

def box17503_11_gram212 : Tree 11 := .split 2 0x82a5a285 1 8 (126722505192529) box17503_11_gram213 box17503_11_gram226
theorem box17503_11_gram212_checked : box17503_11_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram196_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram212_run box17503_11_gram212_left_eq box17503_11_gram212_right_eq box17503_11_gram213_checked box17503_11_gram226_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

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
private def box17503_14_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram755_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_14_gram756_run0 : Option (Grid 11) := box17503_14_gram756_run0Rows.map Grid.ofRows
private theorem box17503_14_gram756_run0_eq : (box17503_14_gram755_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5)) = box17503_14_gram756_run0 := by decide +kernel

private theorem box17503_14_gram756_run : box17503_14_gram755_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5) = box17503_14_gram756_run0 :=
  box17503_14_gram756_run0_eq

private def box17503_14_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram756_run0 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram756_left : Option (Grid 11) := box17503_14_gram756_leftRows.map Grid.ofRows
private theorem box17503_14_gram756_left_eq : splitChild? row17503Orientation.signs box17503_14_gram756_run0 0 0 1 8 (56924552795319) false = box17503_14_gram756_left := by decide +kernel

private def box17503_14_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram756_run0 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram756_right : Option (Grid 11) := box17503_14_gram756_rightRows.map Grid.ofRows
private theorem box17503_14_gram756_right_eq : splitChild? row17503Orientation.signs box17503_14_gram756_run0 0 0 1 8 (56924552795319) true = box17503_14_gram756_right := by decide +kernel

private def box17503_14_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram756_left.bind (run row17503Orientation.signs 5 0x86716120618387312180))).map Grid.toRows)
private def box17503_14_gram757_run0 : Option (Grid 11) := box17503_14_gram757_run0Rows.map Grid.ofRows
private theorem box17503_14_gram757_run0_eq : (box17503_14_gram756_left.bind (run row17503Orientation.signs 5 0x86716120618387312180)) = box17503_14_gram757_run0 := by decide +kernel

private theorem box17503_14_gram757_run : box17503_14_gram756_left.bind (run row17503Orientation.signs 5 0x86716120618387312180) = box17503_14_gram757_run0 :=
  box17503_14_gram757_run0_eq

private def box17503_14_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram757_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
private def box17503_14_gram757_left : Option (Grid 11) := box17503_14_gram757_leftRows.map Grid.ofRows
private theorem box17503_14_gram757_left_eq : splitChild? row17503Orientation.signs box17503_14_gram757_run0 0 0 1 10 (126695877778564) false = box17503_14_gram757_left := by decide +kernel

private def box17503_14_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram757_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
private def box17503_14_gram757_right : Option (Grid 11) := box17503_14_gram757_rightRows.map Grid.ofRows
private theorem box17503_14_gram757_right_eq : splitChild? row17503Orientation.signs box17503_14_gram757_run0 0 0 1 10 (126695877778564) true = box17503_14_gram757_right := by decide +kernel

private def box17503_14_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram757_left.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a04081a04184a0408184a0a041408184a1))).map Grid.toRows)
private def box17503_14_gram758_run0 : Option (Grid 11) := box17503_14_gram758_run0Rows.map Grid.ofRows
private theorem box17503_14_gram758_run0_eq : (box17503_14_gram757_left.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a04081a04184a0408184a0a041408184a1)) = box17503_14_gram758_run0 := by decide +kernel

private def box17503_14_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram758_run0.bind (run row17503Orientation.signs 6 0x4081a04184a04081a04184a0))).map Grid.toRows)
private def box17503_14_gram758_run8 : Option (Grid 11) := box17503_14_gram758_run8Rows.map Grid.ofRows
private theorem box17503_14_gram758_run8_eq : (box17503_14_gram758_run0.bind (run row17503Orientation.signs 6 0x4081a04184a04081a04184a0)) = box17503_14_gram758_run8 := by decide +kernel

private theorem box17503_14_gram758_run : box17503_14_gram757_left.bind (run row17503Orientation.signs 14 0x4081a04184a04081a04184a04081a04184a0408184a0a041408184a1) = box17503_14_gram758_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4081a04184a04081a04184a04081a04184a0408184a0a041408184a1 box17503_14_gram758_run0_eq (box17503_14_gram758_run8_eq)

private def box17503_14_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram758_run8 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram758_left : Option (Grid 11) := box17503_14_gram758_leftRows.map Grid.ofRows
private theorem box17503_14_gram758_left_eq : splitChild? row17503Orientation.signs box17503_14_gram758_run8 0 0 8 10 (-176009099206376) false = box17503_14_gram758_left := by decide +kernel

private def box17503_14_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram758_run8 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram758_right : Option (Grid 11) := box17503_14_gram758_rightRows.map Grid.ofRows
private theorem box17503_14_gram758_right_eq : splitChild? row17503Orientation.signs box17503_14_gram758_run8 0 0 8 10 (-176009099206376) true = box17503_14_gram758_right := by decide +kernel

private def box17503_14_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram758_left.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281a0814081a04184a042104081a04184a0))).map Grid.toRows)
private def box17503_14_gram759_run0 : Option (Grid 11) := box17503_14_gram759_run0Rows.map Grid.ofRows
private theorem box17503_14_gram759_run0_eq : (box17503_14_gram758_left.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281a0814081a04184a042104081a04184a0)) = box17503_14_gram759_run0 := by decide +kernel

private def box17503_14_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram759_run0.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281))).map Grid.toRows)
private def box17503_14_gram759_run8 : Option (Grid 11) := box17503_14_gram759_run8Rows.map Grid.ofRows
private theorem box17503_14_gram759_run8_eq : (box17503_14_gram759_run0.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281)) = box17503_14_gram759_run8 := by decide +kernel

private def box17503_14_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram759_run8.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a28590846084825440819041))).map Grid.toRows)
private def box17503_14_gram759_run16 : Option (Grid 11) := box17503_14_gram759_run16Rows.map Grid.ofRows
private theorem box17503_14_gram759_run16_eq : (box17503_14_gram759_run8.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a28590846084825440819041)) = box17503_14_gram759_run16 := by decide +kernel

private def box17503_14_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram759_run16.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240))).map Grid.toRows)
private def box17503_14_gram759_run24 : Option (Grid 11) := box17503_14_gram759_run24Rows.map Grid.ofRows
private theorem box17503_14_gram759_run24_eq : (box17503_14_gram759_run16.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240)) = box17503_14_gram759_run24 := by decide +kernel

private def box17503_14_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram759_run24.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184))).map Grid.toRows)
private def box17503_14_gram759_run32 : Option (Grid 11) := box17503_14_gram759_run32Rows.map Grid.ofRows
private theorem box17503_14_gram759_run32_eq : (box17503_14_gram759_run24.bind (run row17503Orientation.signs 8 0x846286714280824061406420429682a5a28592a461949184)) = box17503_14_gram759_run32 := by decide +kernel

private def box17503_14_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram759_run32.bind (run row17503Orientation.signs 4 0x8462867142808240))).map Grid.toRows)
private def box17503_14_gram759_run40 : Option (Grid 11) := box17503_14_gram759_run40Rows.map Grid.ofRows
private theorem box17503_14_gram759_run40_eq : (box17503_14_gram759_run32.bind (run row17503Orientation.signs 4 0x8462867142808240)) = box17503_14_gram759_run40 := by decide +kernel

private theorem box17503_14_gram759_run : box17503_14_gram758_left.bind (run row17503Orientation.signs 44 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281a0814081a04184a042104081a04184a0) = box17503_14_gram759_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281a0814081a04184a042104081a04184a0 box17503_14_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281 box17503_14_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a28590846084825440819041 box17503_14_gram759_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240 box17503_14_gram759_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x846286714280824061406420429682a5a28592a461949184 box17503_14_gram759_run32_eq (box17503_14_gram759_run40_eq)))))

def box17503_14_gram759 : Tree 11 := .close 44 0x846286714280824061406420429682a5a28592a461949184608482a1408184a0a980428021808240642082a5a2859084608482544081904184a042a0428082a5a285918482544281a0814081a04184a042104081a04184a0
private theorem box17503_14_gram759_checked : box17503_14_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram758_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram759_run (by decide +kernel)

private def box17503_14_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram758_right.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a98021808240421082a5a28590844081904184a042a0a081))).map Grid.toRows)
private def box17503_14_gram760_run0 : Option (Grid 11) := box17503_14_gram760_run0Rows.map Grid.ofRows
private theorem box17503_14_gram760_run0_eq : (box17503_14_gram758_right.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a98021808240421082a5a28590844081904184a042a0a081)) = box17503_14_gram760_run0 := by decide +kernel

private def box17503_14_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run0.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a980218082404210))).map Grid.toRows)
private def box17503_14_gram760_run8 : Option (Grid 11) := box17503_14_gram760_run8Rows.map Grid.ofRows
private theorem box17503_14_gram760_run8_eq : (box17503_14_gram760_run0.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a980218082404210)) = box17503_14_gram760_run8 := by decide +kernel

private def box17503_14_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run8.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a1))).map Grid.toRows)
private def box17503_14_gram760_run16 : Option (Grid 11) := box17503_14_gram760_run16Rows.map Grid.ofRows
private theorem box17503_14_gram760_run16_eq : (box17503_14_gram760_run8.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a1)) = box17503_14_gram760_run16 := by decide +kernel

private def box17503_14_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run16.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420))).map Grid.toRows)
private def box17503_14_gram760_run24 : Option (Grid 11) := box17503_14_gram760_run24Rows.map Grid.ofRows
private theorem box17503_14_gram760_run24_eq : (box17503_14_gram760_run16.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420)) = box17503_14_gram760_run24 := by decide +kernel

private def box17503_14_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run24.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482))).map Grid.toRows)
private def box17503_14_gram760_run32 : Option (Grid 11) := box17503_14_gram760_run32Rows.map Grid.ofRows
private theorem box17503_14_gram760_run32_eq : (box17503_14_gram760_run24.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482)) = box17503_14_gram760_run32 := by decide +kernel

private def box17503_14_gram760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run32.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a98042802180))).map Grid.toRows)
private def box17503_14_gram760_run40 : Option (Grid 11) := box17503_14_gram760_run40Rows.map Grid.ofRows
private theorem box17503_14_gram760_run40_eq : (box17503_14_gram760_run32.bind (run row17503Orientation.signs 8 0x84204296648292a140818671a98042802180)) = box17503_14_gram760_run40 := by decide +kernel

private def box17503_14_gram760_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram760_run40.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_14_gram760_run48 : Option (Grid 11) := box17503_14_gram760_run48Rows.map Grid.ofRows
private theorem box17503_14_gram760_run48_eq : (box17503_14_gram760_run40.bind (run row17503Orientation.signs 1 0x8420)) = box17503_14_gram760_run48 := by decide +kernel

private theorem box17503_14_gram760_run : box17503_14_gram758_right.bind (run row17503Orientation.signs 49 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a98021808240421082a5a28590844081904184a042a0a081) = box17503_14_gram760_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a98021808240421082a5a28590844081904184a042a0a081 box17503_14_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a980218082404210 box17503_14_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a1 box17503_14_gram760_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420 box17503_14_gram760_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482 box17503_14_gram760_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x84204296648292a140818671a98042802180 box17503_14_gram760_run40_eq (box17503_14_gram760_run48_eq))))))

def box17503_14_gram760 : Tree 11 := .close 49 0x84204296648292a140818671a9804280218082408420429682a5a285619491a26482906292a1867182a0a980428021806420612021a882a5a28591a49084608482a142814081904184a0a98021808240421082a5a28590844081904184a042a0a081
private theorem box17503_14_gram760_checked : box17503_14_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram758_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram760_run (by decide +kernel)

def box17503_14_gram758 : Tree 11 := .split 14 0x4081a04184a04081a04184a04081a04184a0408184a0a041408184a1 8 10 (-176009099206376) box17503_14_gram759 box17503_14_gram760
private theorem box17503_14_gram758_checked : box17503_14_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram757_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram758_run box17503_14_gram758_left_eq box17503_14_gram758_right_eq box17503_14_gram759_checked box17503_14_gram760_checked

private def box17503_14_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram757_right.bind (run row17503Orientation.signs 5 0xa04190414310408184a1))).map Grid.toRows)
private def box17503_14_gram761_run0 : Option (Grid 11) := box17503_14_gram761_run0Rows.map Grid.ofRows
private theorem box17503_14_gram761_run0_eq : (box17503_14_gram757_right.bind (run row17503Orientation.signs 5 0xa04190414310408184a1)) = box17503_14_gram761_run0 := by decide +kernel

private theorem box17503_14_gram761_run : box17503_14_gram757_right.bind (run row17503Orientation.signs 5 0xa04190414310408184a1) = box17503_14_gram761_run0 :=
  box17503_14_gram761_run0_eq

private def box17503_14_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram761_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram761_left : Option (Grid 11) := box17503_14_gram761_leftRows.map Grid.ofRows
private theorem box17503_14_gram761_left_eq : splitChild? row17503Orientation.signs box17503_14_gram761_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram761_left := by decide +kernel

private def box17503_14_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram761_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram761_right : Option (Grid 11) := box17503_14_gram761_rightRows.map Grid.ofRows
private theorem box17503_14_gram761_right_eq : splitChild? row17503Orientation.signs box17503_14_gram761_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram761_right := by decide +kernel

private def box17503_14_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram761_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a08442814081904184a0421091a4a084408184a0))).map Grid.toRows)
private def box17503_14_gram762_run0 : Option (Grid 11) := box17503_14_gram762_run0Rows.map Grid.ofRows
private theorem box17503_14_gram762_run0_eq : (box17503_14_gram761_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a08442814081904184a0421091a4a084408184a0)) = box17503_14_gram762_run0 := by decide +kernel

private def box17503_14_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram762_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a0844281))).map Grid.toRows)
private def box17503_14_gram762_run8 : Option (Grid 11) := box17503_14_gram762_run8Rows.map Grid.ofRows
private theorem box17503_14_gram762_run8_eq : (box17503_14_gram762_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a0844281)) = box17503_14_gram762_run8 := by decide +kernel

private def box17503_14_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram762_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a4619491846084))).map Grid.toRows)
private def box17503_14_gram762_run16 : Option (Grid 11) := box17503_14_gram762_run16Rows.map Grid.ofRows
private theorem box17503_14_gram762_run16_eq : (box17503_14_gram762_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a464828671428082406420429682a5a28592a4619491846084)) = box17503_14_gram762_run16 := by decide +kernel

private def box17503_14_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram762_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a46482867142808240))).map Grid.toRows)
private def box17503_14_gram762_run24 : Option (Grid 11) := box17503_14_gram762_run24Rows.map Grid.ofRows
private theorem box17503_14_gram762_run24_eq : (box17503_14_gram762_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a46482867142808240)) = box17503_14_gram762_run24 := by decide +kernel

private def box17503_14_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram762_run24.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_14_gram762_run32 : Option (Grid 11) := box17503_14_gram762_run32Rows.map Grid.ofRows
private theorem box17503_14_gram762_run32_eq : (box17503_14_gram762_run24.bind (run row17503Orientation.signs 1 0x8420)) = box17503_14_gram762_run32 := by decide +kernel

private theorem box17503_14_gram762_run : box17503_14_gram761_left.bind (run row17503Orientation.signs 33 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a08442814081904184a0421091a4a084408184a0) = box17503_14_gram762_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a08442814081904184a0421091a4a084408184a0 box17503_14_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a0844281 box17503_14_gram762_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8420429682a5a28592a464828671428082406420429682a5a28592a4619491846084 box17503_14_gram762_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8420429682a5a28592a46482867142808240 box17503_14_gram762_run24_eq (box17503_14_gram762_run32_eq))))

def box17503_14_gram762 : Tree 11 := .close 33 0x8420429682a5a28592a464828671428082406420429682a5a28592a46194918460848254408184a0428064a9a980a08442814081904184a0421091a4a084408184a0
private theorem box17503_14_gram762_checked : box17503_14_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram761_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram762_run (by decide +kernel)

private theorem box17503_14_gram763_run : box17503_14_gram761_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram761_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram761_right

private def box17503_14_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram761_right 0 0 1 8 (32967693274492) false).map Grid.toRows)
private def box17503_14_gram763_left : Option (Grid 11) := box17503_14_gram763_leftRows.map Grid.ofRows
private theorem box17503_14_gram763_left_eq : splitChild? row17503Orientation.signs box17503_14_gram761_right 0 0 1 8 (32967693274492) false = box17503_14_gram763_left := by decide +kernel

private def box17503_14_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram761_right 0 0 1 8 (32967693274492) true).map Grid.toRows)
private def box17503_14_gram763_right : Option (Grid 11) := box17503_14_gram763_rightRows.map Grid.ofRows
private theorem box17503_14_gram763_right_eq : splitChild? row17503Orientation.signs box17503_14_gram761_right 0 0 1 8 (32967693274492) true = box17503_14_gram763_right := by decide +kernel

private def box17503_14_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram763_left.bind (run row17503Orientation.signs 8 0x862121303210218682a5a28561848254618264814281867184316180218043104210608440818671804187318431))).map Grid.toRows)
private def box17503_14_gram764_run0 : Option (Grid 11) := box17503_14_gram764_run0Rows.map Grid.ofRows
private theorem box17503_14_gram764_run0_eq : (box17503_14_gram763_left.bind (run row17503Orientation.signs 8 0x862121303210218682a5a28561848254618264814281867184316180218043104210608440818671804187318431)) = box17503_14_gram764_run0 := by decide +kernel

private def box17503_14_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram764_run0.bind (run row17503Orientation.signs 8 0x862121303210218682a5a285618482546182648142818671843161802180))).map Grid.toRows)
private def box17503_14_gram764_run8 : Option (Grid 11) := box17503_14_gram764_run8Rows.map Grid.ofRows
private theorem box17503_14_gram764_run8_eq : (box17503_14_gram764_run0.bind (run row17503Orientation.signs 8 0x862121303210218682a5a285618482546182648142818671843161802180)) = box17503_14_gram764_run8 := by decide +kernel

private def box17503_14_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram764_run8.bind (run row17503Orientation.signs 7 0x862121303210218682a5a2856184))).map Grid.toRows)
private def box17503_14_gram764_run16 : Option (Grid 11) := box17503_14_gram764_run16Rows.map Grid.ofRows
private theorem box17503_14_gram764_run16_eq : (box17503_14_gram764_run8.bind (run row17503Orientation.signs 7 0x862121303210218682a5a2856184)) = box17503_14_gram764_run16 := by decide +kernel

private theorem box17503_14_gram764_run : box17503_14_gram763_left.bind (run row17503Orientation.signs 23 0x862121303210218682a5a28561848254618264814281867184316180218043104210608440818671804187318431) = box17503_14_gram764_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x862121303210218682a5a28561848254618264814281867184316180218043104210608440818671804187318431 box17503_14_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x862121303210218682a5a285618482546182648142818671843161802180 box17503_14_gram764_run8_eq (box17503_14_gram764_run16_eq))

def box17503_14_gram764 : Tree 11 := .close 23 0x862121303210218682a5a28561848254618264814281867184316180218043104210608440818671804187318431
private theorem box17503_14_gram764_checked : box17503_14_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram763_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram764_run (by decide +kernel)

private def box17503_14_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram763_right.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a482544281a081a0412180421040818031))).map Grid.toRows)
private def box17503_14_gram765_run0 : Option (Grid 11) := box17503_14_gram765_run0Rows.map Grid.ofRows
private theorem box17503_14_gram765_run0_eq : (box17503_14_gram763_right.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a482544281a081a0412180421040818031)) = box17503_14_gram765_run0 := by decide +kernel

private def box17503_14_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram765_run0.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a4))).map Grid.toRows)
private def box17503_14_gram765_run8 : Option (Grid 11) := box17503_14_gram765_run8Rows.map Grid.ofRows
private theorem box17503_14_gram765_run8_eq : (box17503_14_gram765_run0.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a4)) = box17503_14_gram765_run8 := by decide +kernel

private def box17503_14_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram765_run8.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a0))).map Grid.toRows)
private def box17503_14_gram765_run16 : Option (Grid 11) := box17503_14_gram765_run16Rows.map Grid.ofRows
private theorem box17503_14_gram765_run16_eq : (box17503_14_gram765_run8.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a0)) = box17503_14_gram765_run16 := by decide +kernel

private def box17503_14_gram765_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram765_run16.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a26420))).map Grid.toRows)
private def box17503_14_gram765_run24 : Option (Grid 11) := box17503_14_gram765_run24Rows.map Grid.ofRows
private theorem box17503_14_gram765_run24_eq : (box17503_14_gram765_run16.bind (run row17503Orientation.signs 8 0x864286214280218082406140842064204296619491a26420)) = box17503_14_gram765_run24 := by decide +kernel

private def box17503_14_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram765_run24.bind (run row17503Orientation.signs 4 0x8642862142802180))).map Grid.toRows)
private def box17503_14_gram765_run32 : Option (Grid 11) := box17503_14_gram765_run32Rows.map Grid.ofRows
private theorem box17503_14_gram765_run32_eq : (box17503_14_gram765_run24.bind (run row17503Orientation.signs 4 0x8642862142802180)) = box17503_14_gram765_run32 := by decide +kernel

private theorem box17503_14_gram765_run : box17503_14_gram763_right.bind (run row17503Orientation.signs 36 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a482544281a081a0412180421040818031) = box17503_14_gram765_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a482544281a081a0412180421040818031 box17503_14_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a4 box17503_14_gram765_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a0 box17503_14_gram765_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x864286214280218082406140842064204296619491a26420 box17503_14_gram765_run24_eq (box17503_14_gram765_run32_eq))))

def box17503_14_gram765 : Tree 11 := .close 36 0x864286214280218082406140842064204296619491a2642082a5a285608492a1a2814081867184a082a042a0a9804280612082a5a28591a482544281a081a0412180421040818031
private theorem box17503_14_gram765_checked : box17503_14_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram763_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram765_run (by decide +kernel)

def box17503_14_gram763 : Tree 11 := .split 0 0x0 1 8 (32967693274492) box17503_14_gram764 box17503_14_gram765
private theorem box17503_14_gram763_checked : box17503_14_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram761_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram763_run box17503_14_gram763_left_eq box17503_14_gram763_right_eq box17503_14_gram764_checked box17503_14_gram765_checked

def box17503_14_gram761 : Tree 11 := .split 5 0xa04190414310408184a1 8 10 (-176009099206376) box17503_14_gram762 box17503_14_gram763
private theorem box17503_14_gram761_checked : box17503_14_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram757_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram761_run box17503_14_gram761_left_eq box17503_14_gram761_right_eq box17503_14_gram762_checked box17503_14_gram763_checked

def box17503_14_gram757 : Tree 11 := .split 5 0x86716120618387312180 1 10 (126695877778564) box17503_14_gram758 box17503_14_gram761
private theorem box17503_14_gram757_checked : box17503_14_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram756_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram757_run box17503_14_gram757_left_eq box17503_14_gram757_right_eq box17503_14_gram758_checked box17503_14_gram761_checked

private def box17503_14_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram756_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram766_run0 : Option (Grid 11) := box17503_14_gram766_run0Rows.map Grid.ofRows
private theorem box17503_14_gram766_run0_eq : (box17503_14_gram756_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram766_run0 := by decide +kernel

private theorem box17503_14_gram766_run : box17503_14_gram756_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram766_run0 :=
  box17503_14_gram766_run0_eq

private def box17503_14_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram766_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
private def box17503_14_gram766_left : Option (Grid 11) := box17503_14_gram766_leftRows.map Grid.ofRows
private theorem box17503_14_gram766_left_eq : splitChild? row17503Orientation.signs box17503_14_gram766_run0 0 0 1 10 (126695877778564) false = box17503_14_gram766_left := by decide +kernel

private def box17503_14_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram766_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
private def box17503_14_gram766_right : Option (Grid 11) := box17503_14_gram766_rightRows.map Grid.ofRows
private theorem box17503_14_gram766_right_eq : splitChild? row17503Orientation.signs box17503_14_gram766_run0 0 0 1 10 (126695877778564) true = box17503_14_gram766_right := by decide +kernel

private def box17503_14_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram766_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1))).map Grid.toRows)
private def box17503_14_gram767_run0 : Option (Grid 11) := box17503_14_gram767_run0Rows.map Grid.ofRows
private theorem box17503_14_gram767_run0_eq : (box17503_14_gram766_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1)) = box17503_14_gram767_run0 := by decide +kernel

private theorem box17503_14_gram767_run : box17503_14_gram766_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1) = box17503_14_gram767_run0 :=
  box17503_14_gram767_run0_eq

private def box17503_14_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram767_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram767_left : Option (Grid 11) := box17503_14_gram767_leftRows.map Grid.ofRows
private theorem box17503_14_gram767_left_eq : splitChild? row17503Orientation.signs box17503_14_gram767_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram767_left := by decide +kernel

private def box17503_14_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram767_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram767_right : Option (Grid 11) := box17503_14_gram767_rightRows.map Grid.ofRows
private theorem box17503_14_gram767_right_eq : splitChild? row17503Orientation.signs box17503_14_gram767_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram767_right := by decide +kernel

private def box17503_14_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram767_left.bind (run row17503Orientation.signs 2 0x91a884a0))).map Grid.toRows)
private def box17503_14_gram768_run0 : Option (Grid 11) := box17503_14_gram768_run0Rows.map Grid.ofRows
private theorem box17503_14_gram768_run0_eq : (box17503_14_gram767_left.bind (run row17503Orientation.signs 2 0x91a884a0)) = box17503_14_gram768_run0 := by decide +kernel

private theorem box17503_14_gram768_run : box17503_14_gram767_left.bind (run row17503Orientation.signs 2 0x91a884a0) = box17503_14_gram768_run0 :=
  box17503_14_gram768_run0_eq

private def box17503_14_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram768_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram768_left : Option (Grid 11) := box17503_14_gram768_leftRows.map Grid.ofRows
private theorem box17503_14_gram768_left_eq : splitChild? row17503Orientation.signs box17503_14_gram768_run0 0 0 1 8 (80881412316146) false = box17503_14_gram768_left := by decide +kernel

private def box17503_14_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram768_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram768_right : Option (Grid 11) := box17503_14_gram768_rightRows.map Grid.ofRows
private theorem box17503_14_gram768_right_eq : splitChild? row17503Orientation.signs box17503_14_gram768_run0 0 0 1 8 (80881412316146) true = box17503_14_gram768_right := by decide +kernel

private def box17503_14_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram768_left.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041904184a042804210a081408180312180))).map Grid.toRows)
private def box17503_14_gram769_run0 : Option (Grid 11) := box17503_14_gram769_run0Rows.map Grid.ofRows
private theorem box17503_14_gram769_run0_eq : (box17503_14_gram768_left.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041904184a042804210a081408180312180)) = box17503_14_gram769_run0 := by decide +kernel

private def box17503_14_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram769_run0.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041))).map Grid.toRows)
private def box17503_14_gram769_run8 : Option (Grid 11) := box17503_14_gram769_run8Rows.map Grid.ofRows
private theorem box17503_14_gram769_run8_eq : (box17503_14_gram769_run0.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041)) = box17503_14_gram769_run8 := by decide +kernel

private def box17503_14_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram769_run8.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980))).map Grid.toRows)
private def box17503_14_gram769_run16 : Option (Grid 11) := box17503_14_gram769_run16Rows.map Grid.ofRows
private theorem box17503_14_gram769_run16_eq : (box17503_14_gram769_run8.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980)) = box17503_14_gram769_run16 := by decide +kernel

private def box17503_14_gram769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram769_run16.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280))).map Grid.toRows)
private def box17503_14_gram769_run24 : Option (Grid 11) := box17503_14_gram769_run24Rows.map Grid.ofRows
private theorem box17503_14_gram769_run24_eq : (box17503_14_gram769_run16.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280)) = box17503_14_gram769_run24 := by decide +kernel

private def box17503_14_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram769_run24.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a285))).map Grid.toRows)
private def box17503_14_gram769_run32 : Option (Grid 11) := box17503_14_gram769_run32Rows.map Grid.ofRows
private theorem box17503_14_gram769_run32_eq : (box17503_14_gram769_run24.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082407296427682a5a285)) = box17503_14_gram769_run32 := by decide +kernel

private def box17503_14_gram769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram769_run32.bind (run row17503Orientation.signs 4 0x9862864292a18671))).map Grid.toRows)
private def box17503_14_gram769_run40 : Option (Grid 11) := box17503_14_gram769_run40Rows.map Grid.ofRows
private theorem box17503_14_gram769_run40_eq : (box17503_14_gram769_run32.bind (run row17503Orientation.signs 4 0x9862864292a18671)) = box17503_14_gram769_run40 := by decide +kernel

private theorem box17503_14_gram769_run : box17503_14_gram768_left.bind (run row17503Orientation.signs 44 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041904184a042804210a081408180312180) = box17503_14_gram769_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041904184a042804210a081408180312180 box17503_14_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041 box17503_14_gram769_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980 box17503_14_gram769_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280 box17503_14_gram769_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9862864292a1867187214280218082407296427682a5a285 box17503_14_gram769_run32_eq (box17503_14_gram769_run40_eq)))))

def box17503_14_gram769 : Tree 11 := .close 44 0x9862864292a1867187214280218082407296427682a5a28592a4619491a297817281872182a04280218064a9729682a5a28592a48254a980428082a5a285825474a174819081a041904184a042804210a081408180312180
private theorem box17503_14_gram769_checked : box17503_14_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram768_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram769_run (by decide +kernel)

private def box17503_14_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram768_right.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031))).map Grid.toRows)
private def box17503_14_gram770_run0 : Option (Grid 11) := box17503_14_gram770_run0Rows.map Grid.ofRows
private theorem box17503_14_gram770_run0_eq : (box17503_14_gram768_right.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031)) = box17503_14_gram770_run0 := by decide +kernel

private def box17503_14_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram770_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281))).map Grid.toRows)
private def box17503_14_gram770_run8 : Option (Grid 11) := box17503_14_gram770_run8Rows.map Grid.ofRows
private theorem box17503_14_gram770_run8_eq : (box17503_14_gram770_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281)) = box17503_14_gram770_run8 := by decide +kernel

private def box17503_14_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram770_run8.bind (run row17503Orientation.signs 5 0x42966482428082404296))).map Grid.toRows)
private def box17503_14_gram770_run16 : Option (Grid 11) := box17503_14_gram770_run16Rows.map Grid.ofRows
private theorem box17503_14_gram770_run16_eq : (box17503_14_gram770_run8.bind (run row17503Orientation.signs 5 0x42966482428082404296)) = box17503_14_gram770_run16 := by decide +kernel

private theorem box17503_14_gram770_run : box17503_14_gram768_right.bind (run row17503Orientation.signs 21 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031) = box17503_14_gram770_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031 box17503_14_gram770_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4296648242808240429682a5a285825492a1428064a9a9804281 box17503_14_gram770_run8_eq (box17503_14_gram770_run16_eq))

def box17503_14_gram770 : Tree 11 := .close 21 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031
private theorem box17503_14_gram770_checked : box17503_14_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram768_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram770_run (by decide +kernel)

def box17503_14_gram768 : Tree 11 := .split 2 0x91a884a0 1 8 (80881412316146) box17503_14_gram769 box17503_14_gram770
private theorem box17503_14_gram768_checked : box17503_14_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram767_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram768_run box17503_14_gram768_left_eq box17503_14_gram768_right_eq box17503_14_gram769_checked box17503_14_gram770_checked

private theorem box17503_14_gram771_run : box17503_14_gram767_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram767_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram767_right

private def box17503_14_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram767_right 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram771_left : Option (Grid 11) := box17503_14_gram771_leftRows.map Grid.ofRows
private theorem box17503_14_gram771_left_eq : splitChild? row17503Orientation.signs box17503_14_gram767_right 0 0 1 8 (80881412316146) false = box17503_14_gram771_left := by decide +kernel

private def box17503_14_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram767_right 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram771_right : Option (Grid 11) := box17503_14_gram771_rightRows.map Grid.ofRows
private theorem box17503_14_gram771_right_eq : splitChild? row17503Orientation.signs box17503_14_gram767_right 0 0 1 8 (80881412316146) true = box17503_14_gram771_right := by decide +kernel

private def box17503_14_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram771_left.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a04280421050a884a1a081408180312180))).map Grid.toRows)
private def box17503_14_gram772_run0 : Option (Grid 11) := box17503_14_gram772_run0Rows.map Grid.ofRows
private theorem box17503_14_gram772_run0_eq : (box17503_14_gram771_left.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a04280421050a884a1a081408180312180)) = box17503_14_gram772_run0 := by decide +kernel

private def box17503_14_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram772_run0.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a0))).map Grid.toRows)
private def box17503_14_gram772_run8 : Option (Grid 11) := box17503_14_gram772_run8Rows.map Grid.ofRows
private theorem box17503_14_gram772_run8_eq : (box17503_14_gram772_run0.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a0)) = box17503_14_gram772_run8 := by decide +kernel

private def box17503_14_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram772_run8.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980))).map Grid.toRows)
private def box17503_14_gram772_run16 : Option (Grid 11) := box17503_14_gram772_run16Rows.map Grid.ofRows
private theorem box17503_14_gram772_run16_eq : (box17503_14_gram772_run8.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980)) = box17503_14_gram772_run16 := by decide +kernel

private def box17503_14_gram772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram772_run16.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a19081))).map Grid.toRows)
private def box17503_14_gram772_run24 : Option (Grid 11) := box17503_14_gram772_run24Rows.map Grid.ofRows
private theorem box17503_14_gram772_run24_eq : (box17503_14_gram772_run16.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a19081)) = box17503_14_gram772_run24 := by decide +kernel

private def box17503_14_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram772_run24.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480))).map Grid.toRows)
private def box17503_14_gram772_run32 : Option (Grid 11) := box17503_14_gram772_run32Rows.map Grid.ofRows
private theorem box17503_14_gram772_run32_eq : (box17503_14_gram772_run24.bind (run row17503Orientation.signs 8 0x80648692648260826052408184a092a06480)) = box17503_14_gram772_run32 := by decide +kernel

private def box17503_14_gram772_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram772_run32.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_14_gram772_run40 : Option (Grid 11) := box17503_14_gram772_run40Rows.map Grid.ofRows
private theorem box17503_14_gram772_run40_eq : (box17503_14_gram772_run32.bind (run row17503Orientation.signs 1 0x8064)) = box17503_14_gram772_run40 := by decide +kernel

private theorem box17503_14_gram772_run : box17503_14_gram771_left.bind (run row17503Orientation.signs 41 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a04280421050a884a1a081408180312180) = box17503_14_gram772_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a04280421050a884a1a081408180312180 box17503_14_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a0 box17503_14_gram772_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980 box17503_14_gram772_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a19081 box17503_14_gram772_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x80648692648260826052408184a092a06480 box17503_14_gram772_run32_eq (box17503_14_gram772_run40_eq)))))

def box17503_14_gram772 : Tree 11 := .close 41 0x80648692648260826052408184a092a06480a94090a250a28692a082508292a1908182a0218082a5a28591a282a1a281a980218082a5a28590848254904184a042a04280421050a884a1a081408180312180
private theorem box17503_14_gram772_checked : box17503_14_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram771_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram772_run (by decide +kernel)

private def box17503_14_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram771_right.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a98042804210218084a19781a081408187318031))).map Grid.toRows)
private def box17503_14_gram773_run0 : Option (Grid 11) := box17503_14_gram773_run0Rows.map Grid.ofRows
private theorem box17503_14_gram773_run0_eq : (box17503_14_gram771_right.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a98042804210218084a19781a081408187318031)) = box17503_14_gram773_run0 := by decide +kernel

private def box17503_14_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run0.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a9804280))).map Grid.toRows)
private def box17503_14_gram773_run8 : Option (Grid 11) := box17503_14_gram773_run8Rows.map Grid.ofRows
private theorem box17503_14_gram773_run8_eq : (box17503_14_gram773_run0.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a9804280)) = box17503_14_gram773_run8 := by decide +kernel

private def box17503_14_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run8.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a285))).map Grid.toRows)
private def box17503_14_gram773_run16 : Option (Grid 11) := box17503_14_gram773_run16Rows.map Grid.ofRows
private theorem box17503_14_gram773_run16_eq : (box17503_14_gram773_run8.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a285)) = box17503_14_gram773_run16 := by decide +kernel

private def box17503_14_gram773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run16.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180))).map Grid.toRows)
private def box17503_14_gram773_run24 : Option (Grid 11) := box17503_14_gram773_run24Rows.map Grid.ofRows
private theorem box17503_14_gram773_run24_eq : (box17503_14_gram773_run16.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180)) = box17503_14_gram773_run24 := by decide +kernel

private def box17503_14_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run24.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2))).map Grid.toRows)
private def box17503_14_gram773_run32 : Option (Grid 11) := box17503_14_gram773_run32Rows.map Grid.ofRows
private theorem box17503_14_gram773_run32_eq : (box17503_14_gram773_run24.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2)) = box17503_14_gram773_run32 := by decide +kernel

private def box17503_14_gram773_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run32.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481))).map Grid.toRows)
private def box17503_14_gram773_run40 : Option (Grid 11) := box17503_14_gram773_run40Rows.map Grid.ofRows
private theorem box17503_14_gram773_run40_eq : (box17503_14_gram773_run32.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481)) = box17503_14_gram773_run40 := by decide +kernel

private def box17503_14_gram773_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run40.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a97296))).map Grid.toRows)
private def box17503_14_gram773_run48 : Option (Grid 11) := box17503_14_gram773_run48Rows.map Grid.ofRows
private theorem box17503_14_gram773_run48_eq : (box17503_14_gram773_run40.bind (run row17503Orientation.signs 8 0x21766194648272a18240427682a5a285824064a97296)) = box17503_14_gram773_run48 := by decide +kernel

private def box17503_14_gram773_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram773_run48.bind (run row17503Orientation.signs 3 0x217661946482))).map Grid.toRows)
private def box17503_14_gram773_run56 : Option (Grid 11) := box17503_14_gram773_run56Rows.map Grid.ofRows
private theorem box17503_14_gram773_run56_eq : (box17503_14_gram773_run48.bind (run row17503Orientation.signs 3 0x217661946482)) = box17503_14_gram773_run56 := by decide +kernel

private theorem box17503_14_gram773_run : box17503_14_gram771_right.bind (run row17503Orientation.signs 59 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a98042804210218084a19781a081408187318031) = box17503_14_gram773_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a98042804210218084a19781a081408187318031 box17503_14_gram773_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a9804280 box17503_14_gram773_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a285 box17503_14_gram773_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180 box17503_14_gram773_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2 box17503_14_gram773_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481 box17503_14_gram773_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194648272a18240427682a5a285824064a97296 box17503_14_gram773_run48_eq (box17503_14_gram773_run56_eq)))))))

def box17503_14_gram773 : Tree 11 := .close 59 0x21766194648272a18240427682a5a285824064a972964276a6928692976274a192a172a17481849091802180a94064a9729682a590a2a69292a19081a28591a2a082a9802180908182a090a491a2a08292a182a5a28582a02180a28582a0a2858254a98042804210218084a19781a081408187318031
private theorem box17503_14_gram773_checked : box17503_14_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram771_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram773_run (by decide +kernel)

def box17503_14_gram771 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram772 box17503_14_gram773
private theorem box17503_14_gram771_checked : box17503_14_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram767_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram771_run box17503_14_gram771_left_eq box17503_14_gram771_right_eq box17503_14_gram772_checked box17503_14_gram773_checked

def box17503_14_gram767 : Tree 11 := .split 4 0xa0419041408184a1 8 10 (-176009099206376) box17503_14_gram768 box17503_14_gram771
private theorem box17503_14_gram767_checked : box17503_14_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram766_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram767_run box17503_14_gram767_left_eq box17503_14_gram767_right_eq box17503_14_gram768_checked box17503_14_gram771_checked

private def box17503_14_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram766_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1))).map Grid.toRows)
private def box17503_14_gram774_run0 : Option (Grid 11) := box17503_14_gram774_run0Rows.map Grid.ofRows
private theorem box17503_14_gram774_run0_eq : (box17503_14_gram766_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1)) = box17503_14_gram774_run0 := by decide +kernel

private theorem box17503_14_gram774_run : box17503_14_gram766_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1) = box17503_14_gram774_run0 :=
  box17503_14_gram774_run0_eq

private def box17503_14_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram774_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram774_left : Option (Grid 11) := box17503_14_gram774_leftRows.map Grid.ofRows
private theorem box17503_14_gram774_left_eq : splitChild? row17503Orientation.signs box17503_14_gram774_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram774_left := by decide +kernel

private def box17503_14_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram774_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram774_right : Option (Grid 11) := box17503_14_gram774_rightRows.map Grid.ofRows
private theorem box17503_14_gram774_right_eq : splitChild? row17503Orientation.signs box17503_14_gram774_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram774_right := by decide +kernel

private def box17503_14_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram774_left.bind (run row17503Orientation.signs 8 0x64a96194a98084a964a99081a94191a887a1))).map Grid.toRows)
private def box17503_14_gram775_run0 : Option (Grid 11) := box17503_14_gram775_run0Rows.map Grid.ofRows
private theorem box17503_14_gram775_run0_eq : (box17503_14_gram774_left.bind (run row17503Orientation.signs 8 0x64a96194a98084a964a99081a94191a887a1)) = box17503_14_gram775_run0 := by decide +kernel

private def box17503_14_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram775_run0.bind (run row17503Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box17503_14_gram775_run8 : Option (Grid 11) := box17503_14_gram775_run8Rows.map Grid.ofRows
private theorem box17503_14_gram775_run8_eq : (box17503_14_gram775_run0.bind (run row17503Orientation.signs 1 0x64a9)) = box17503_14_gram775_run8 := by decide +kernel

private theorem box17503_14_gram775_run : box17503_14_gram774_left.bind (run row17503Orientation.signs 9 0x64a96194a98084a964a99081a94191a887a1) = box17503_14_gram775_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x64a96194a98084a964a99081a94191a887a1 box17503_14_gram775_run0_eq (box17503_14_gram775_run8_eq)

private def box17503_14_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram775_run8 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram775_left : Option (Grid 11) := box17503_14_gram775_leftRows.map Grid.ofRows
private theorem box17503_14_gram775_left_eq : splitChild? row17503Orientation.signs box17503_14_gram775_run8 0 0 1 8 (80881412316146) false = box17503_14_gram775_left := by decide +kernel

private def box17503_14_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram775_run8 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram775_right : Option (Grid 11) := box17503_14_gram775_rightRows.map Grid.ofRows
private theorem box17503_14_gram775_right_eq : splitChild? row17503Orientation.signs box17503_14_gram775_run8 0 0 1 8 (80881412316146) true = box17503_14_gram775_right := by decide +kernel

private def box17503_14_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram775_left.bind (run row17503Orientation.signs 8 0x42966482928184a0428082404210429692a14081867180312180))).map Grid.toRows)
private def box17503_14_gram776_run0 : Option (Grid 11) := box17503_14_gram776_run0Rows.map Grid.ofRows
private theorem box17503_14_gram776_run0_eq : (box17503_14_gram775_left.bind (run row17503Orientation.signs 8 0x42966482928184a0428082404210429692a14081867180312180)) = box17503_14_gram776_run0 := by decide +kernel

private def box17503_14_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram776_run0.bind (run row17503Orientation.signs 5 0x42966482928184a04280))).map Grid.toRows)
private def box17503_14_gram776_run8 : Option (Grid 11) := box17503_14_gram776_run8Rows.map Grid.ofRows
private theorem box17503_14_gram776_run8_eq : (box17503_14_gram776_run0.bind (run row17503Orientation.signs 5 0x42966482928184a04280)) = box17503_14_gram776_run8 := by decide +kernel

private theorem box17503_14_gram776_run : box17503_14_gram775_left.bind (run row17503Orientation.signs 13 0x42966482928184a0428082404210429692a14081867180312180) = box17503_14_gram776_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x42966482928184a0428082404210429692a14081867180312180 box17503_14_gram776_run0_eq (box17503_14_gram776_run8_eq)

def box17503_14_gram776 : Tree 11 := .close 13 0x42966482928184a0428082404210429692a14081867180312180
private theorem box17503_14_gram776_checked : box17503_14_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram775_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram776_run (by decide +kernel)

private def box17503_14_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram775_right.bind (run row17503Orientation.signs 8 0x42966482867142808240429682a5a2856194825492a1428142a02180718387a184a1a08140818031))).map Grid.toRows)
private def box17503_14_gram777_run0 : Option (Grid 11) := box17503_14_gram777_run0Rows.map Grid.ofRows
private theorem box17503_14_gram777_run0_eq : (box17503_14_gram775_right.bind (run row17503Orientation.signs 8 0x42966482867142808240429682a5a2856194825492a1428142a02180718387a184a1a08140818031)) = box17503_14_gram777_run0 := by decide +kernel

private def box17503_14_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram777_run0.bind (run row17503Orientation.signs 8 0x42966482867142808240429682a5a2856194825492a14281))).map Grid.toRows)
private def box17503_14_gram777_run8 : Option (Grid 11) := box17503_14_gram777_run8Rows.map Grid.ofRows
private theorem box17503_14_gram777_run8_eq : (box17503_14_gram777_run0.bind (run row17503Orientation.signs 8 0x42966482867142808240429682a5a2856194825492a14281)) = box17503_14_gram777_run8 := by decide +kernel

private def box17503_14_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram777_run8.bind (run row17503Orientation.signs 4 0x4296648286714280))).map Grid.toRows)
private def box17503_14_gram777_run16 : Option (Grid 11) := box17503_14_gram777_run16Rows.map Grid.ofRows
private theorem box17503_14_gram777_run16_eq : (box17503_14_gram777_run8.bind (run row17503Orientation.signs 4 0x4296648286714280)) = box17503_14_gram777_run16 := by decide +kernel

private theorem box17503_14_gram777_run : box17503_14_gram775_right.bind (run row17503Orientation.signs 20 0x42966482867142808240429682a5a2856194825492a1428142a02180718387a184a1a08140818031) = box17503_14_gram777_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x42966482867142808240429682a5a2856194825492a1428142a02180718387a184a1a08140818031 box17503_14_gram777_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x42966482867142808240429682a5a2856194825492a14281 box17503_14_gram777_run8_eq (box17503_14_gram777_run16_eq))

def box17503_14_gram777 : Tree 11 := .close 20 0x42966482867142808240429682a5a2856194825492a1428142a02180718387a184a1a08140818031
private theorem box17503_14_gram777_checked : box17503_14_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram777_run (by decide +kernel)

def box17503_14_gram775 : Tree 11 := .split 9 0x64a96194a98084a964a99081a94191a887a1 1 8 (80881412316146) box17503_14_gram776 box17503_14_gram777
private theorem box17503_14_gram775_checked : box17503_14_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram774_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram775_run box17503_14_gram775_left_eq box17503_14_gram775_right_eq box17503_14_gram776_checked box17503_14_gram777_checked

private theorem box17503_14_gram778_run : box17503_14_gram774_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram774_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram774_right

private def box17503_14_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram774_right 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram778_left : Option (Grid 11) := box17503_14_gram778_leftRows.map Grid.ofRows
private theorem box17503_14_gram778_left_eq : splitChild? row17503Orientation.signs box17503_14_gram774_right 0 0 1 8 (80881412316146) false = box17503_14_gram778_left := by decide +kernel

private def box17503_14_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram774_right 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram778_right : Option (Grid 11) := box17503_14_gram778_rightRows.map Grid.ofRows
private theorem box17503_14_gram778_right_eq : splitChild? row17503Orientation.signs box17503_14_gram774_right 0 0 1 8 (80881412316146) true = box17503_14_gram778_right := by decide +kernel

private def box17503_14_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram778_left.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a0814081a041421084a14081873180312180))).map Grid.toRows)
private def box17503_14_gram779_run0 : Option (Grid 11) := box17503_14_gram779_run0Rows.map Grid.ofRows
private theorem box17503_14_gram779_run0_eq : (box17503_14_gram778_left.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a0814081a041421084a14081873180312180)) = box17503_14_gram779_run0 := by decide +kernel

private def box17503_14_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run0.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a081))).map Grid.toRows)
private def box17503_14_gram779_run8 : Option (Grid 11) := box17503_14_gram779_run8Rows.map Grid.ofRows
private theorem box17503_14_gram779_run8_eq : (box17503_14_gram779_run0.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a081)) = box17503_14_gram779_run8 := by decide +kernel

private def box17503_14_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run8.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285))).map Grid.toRows)
private def box17503_14_gram779_run16 : Option (Grid 11) := box17503_14_gram779_run16Rows.map Grid.ofRows
private theorem box17503_14_gram779_run16_eq : (box17503_14_gram779_run8.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285)) = box17503_14_gram779_run16 := by decide +kernel

private def box17503_14_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run16.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5))).map Grid.toRows)
private def box17503_14_gram779_run24 : Option (Grid 11) := box17503_14_gram779_run24Rows.map Grid.ofRows
private theorem box17503_14_gram779_run24_eq : (box17503_14_gram779_run16.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5)) = box17503_14_gram779_run24 := by decide +kernel

private def box17503_14_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run24.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a1))).map Grid.toRows)
private def box17503_14_gram779_run32 : Option (Grid 11) := box17503_14_gram779_run32Rows.map Grid.ofRows
private theorem box17503_14_gram779_run32_eq : (box17503_14_gram779_run24.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a1)) = box17503_14_gram779_run32 := by decide +kernel

private def box17503_14_gram779_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run32.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180))).map Grid.toRows)
private def box17503_14_gram779_run40 : Option (Grid 11) := box17503_14_gram779_run40Rows.map Grid.ofRows
private theorem box17503_14_gram779_run40_eq : (box17503_14_gram779_run32.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180)) = box17503_14_gram779_run40 := by decide +kernel

private def box17503_14_gram779_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run40.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5))).map Grid.toRows)
private def box17503_14_gram779_run48 : Option (Grid 11) := box17503_14_gram779_run48Rows.map Grid.ofRows
private theorem box17503_14_gram779_run48_eq : (box17503_14_gram779_run40.bind (run row17503Orientation.signs 8 0x429664828671872121808240612064a9429682a5)) = box17503_14_gram779_run48 := by decide +kernel

private def box17503_14_gram779_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram779_run48.bind (run row17503Orientation.signs 2 0x42966482))).map Grid.toRows)
private def box17503_14_gram779_run56 : Option (Grid 11) := box17503_14_gram779_run56Rows.map Grid.ofRows
private theorem box17503_14_gram779_run56_eq : (box17503_14_gram779_run48.bind (run row17503Orientation.signs 2 0x42966482)) = box17503_14_gram779_run56 := by decide +kernel

private theorem box17503_14_gram779_run : box17503_14_gram778_left.bind (run row17503Orientation.signs 58 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a0814081a041421084a14081873180312180) = box17503_14_gram779_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a0814081a041421084a14081873180312180 box17503_14_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a081 box17503_14_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285 box17503_14_gram779_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5 box17503_14_gram779_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a1 box17503_14_gram779_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180 box17503_14_gram779_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x429664828671872121808240612064a9429682a5 box17503_14_gram779_run48_eq (box17503_14_gram779_run56_eq)))))))

def box17503_14_gram779 : Tree 11 := .close 58 0x429664828671872121808240612064a9429682a5619491a2a692605292a1849042802180a94064a950a8729690a2a692a08292a197819081a28591a282a0a980218082a5a285a082908182a082a5a28582a0a285918490848254408184a042804281a0814081a041421084a14081873180312180
private theorem box17503_14_gram779_checked : box17503_14_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram778_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram779_run (by decide +kernel)

private def box17503_14_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram778_right.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a98042804210321093819081218053a891a884a1a08140818031))).map Grid.toRows)
private def box17503_14_gram780_run0 : Option (Grid 11) := box17503_14_gram780_run0Rows.map Grid.ofRows
private theorem box17503_14_gram780_run0_eq : (box17503_14_gram778_right.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a98042804210321093819081218053a891a884a1a08140818031)) = box17503_14_gram780_run0 := by decide +kernel

private def box17503_14_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram780_run0.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a9804280421032109381))).map Grid.toRows)
private def box17503_14_gram780_run8 : Option (Grid 11) := box17503_14_gram780_run8Rows.map Grid.ofRows
private theorem box17503_14_gram780_run8_eq : (box17503_14_gram780_run0.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a9804280421032109381)) = box17503_14_gram780_run8 := by decide +kernel

private def box17503_14_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram780_run8.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385))).map Grid.toRows)
private def box17503_14_gram780_run16 : Option (Grid 11) := box17503_14_gram780_run16Rows.map Grid.ofRows
private theorem box17503_14_gram780_run16_eq : (box17503_14_gram780_run8.bind (run row17503Orientation.signs 8 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385)) = box17503_14_gram780_run16 := by decide +kernel

private def box17503_14_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram780_run16.bind (run row17503Orientation.signs 7 0x82a5a385a285825454a293a853a8))).map Grid.toRows)
private def box17503_14_gram780_run24 : Option (Grid 11) := box17503_14_gram780_run24Rows.map Grid.ofRows
private theorem box17503_14_gram780_run24_eq : (box17503_14_gram780_run16.bind (run row17503Orientation.signs 7 0x82a5a385a285825454a293a853a8)) = box17503_14_gram780_run24 := by decide +kernel

private theorem box17503_14_gram780_run : box17503_14_gram778_right.bind (run row17503Orientation.signs 31 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a98042804210321093819081218053a891a884a1a08140818031) = box17503_14_gram780_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a98042804210321093819081218053a891a884a1a08140818031 box17503_14_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a9804280421032109381 box17503_14_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385 box17503_14_gram780_run16_eq (box17503_14_gram780_run24_eq)))

private def box17503_14_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram780_run24 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram780_left : Option (Grid 11) := box17503_14_gram780_leftRows.map Grid.ofRows
private theorem box17503_14_gram780_left_eq : splitChild? row17503Orientation.signs box17503_14_gram780_run24 0 0 1 10 (139024183135517) false = box17503_14_gram780_left := by decide +kernel

private def box17503_14_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram780_run24 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram780_right : Option (Grid 11) := box17503_14_gram780_rightRows.map Grid.ofRows
private theorem box17503_14_gram780_right_eq : splitChild? row17503Orientation.signs box17503_14_gram780_run24 0 0 1 10 (139024183135517) true = box17503_14_gram780_right := by decide +kernel

private def box17503_14_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram780_left.bind (run row17503Orientation.signs 5 0xa2858254428084a1a041))).map Grid.toRows)
private def box17503_14_gram781_run0 : Option (Grid 11) := box17503_14_gram781_run0Rows.map Grid.ofRows
private theorem box17503_14_gram781_run0_eq : (box17503_14_gram780_left.bind (run row17503Orientation.signs 5 0xa2858254428084a1a041)) = box17503_14_gram781_run0 := by decide +kernel

private theorem box17503_14_gram781_run : box17503_14_gram780_left.bind (run row17503Orientation.signs 5 0xa2858254428084a1a041) = box17503_14_gram781_run0 :=
  box17503_14_gram781_run0_eq

private def box17503_14_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram781_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram781_left : Option (Grid 11) := box17503_14_gram781_leftRows.map Grid.ofRows
private theorem box17503_14_gram781_left_eq : splitChild? row17503Orientation.signs box17503_14_gram781_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram781_left := by decide +kernel

private def box17503_14_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram781_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram781_right : Option (Grid 11) := box17503_14_gram781_rightRows.map Grid.ofRows
private theorem box17503_14_gram781_right_eq : splitChild? row17503Orientation.signs box17503_14_gram781_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram781_right := by decide +kernel

private def box17503_14_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram781_left.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a3212180824064a995a891a895a387a184a192a1a980))).map Grid.toRows)
private def box17503_14_gram782_run0 : Option (Grid 11) := box17503_14_gram782_run0Rows.map Grid.ofRows
private theorem box17503_14_gram782_run0_eq : (box17503_14_gram781_left.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a3212180824064a995a891a895a387a184a192a1a980)) = box17503_14_gram782_run0 := by decide +kernel

private def box17503_14_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram782_run0.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a32121808240))).map Grid.toRows)
private def box17503_14_gram782_run8 : Option (Grid 11) := box17503_14_gram782_run8Rows.map Grid.ofRows
private theorem box17503_14_gram782_run8_eq : (box17503_14_gram782_run0.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a32121808240)) = box17503_14_gram782_run8 := by decide +kernel

private def box17503_14_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram782_run8.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5))).map Grid.toRows)
private def box17503_14_gram782_run16 : Option (Grid 11) := box17503_14_gram782_run16Rows.map Grid.ofRows
private theorem box17503_14_gram782_run16_eq : (box17503_14_gram782_run8.bind (run row17503Orientation.signs 8 0x61949164648261826152867142802180824061205198429682a5)) = box17503_14_gram782_run16 := by decide +kernel

private def box17503_14_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram782_run16.bind (run row17503Orientation.signs 5 0x61949164648261826152))).map Grid.toRows)
private def box17503_14_gram782_run24 : Option (Grid 11) := box17503_14_gram782_run24Rows.map Grid.ofRows
private theorem box17503_14_gram782_run24_eq : (box17503_14_gram782_run16.bind (run row17503Orientation.signs 5 0x61949164648261826152)) = box17503_14_gram782_run24 := by decide +kernel

private theorem box17503_14_gram782_run : box17503_14_gram781_left.bind (run row17503Orientation.signs 29 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a3212180824064a995a891a895a387a184a192a1a980) = box17503_14_gram782_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a3212180824064a995a891a895a387a184a192a1a980 box17503_14_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a32121808240 box17503_14_gram782_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x61949164648261826152867142802180824061205198429682a5 box17503_14_gram782_run16_eq (box17503_14_gram782_run24_eq)))

def box17503_14_gram782 : Tree 11 := .close 29 0x61949164648261826152867142802180824061205198429682a5a285619495a365929381a3212180824064a995a891a895a387a184a192a1a980
private theorem box17503_14_gram782_checked : box17503_14_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram781_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram782_run (by decide +kernel)

private def box17503_14_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram781_right.bind (run row17503Orientation.signs 8 0x812082102176619491a2648272a1648042802180612082a5a2858692605292a182a050a882a5a285a08282a1a081))).map Grid.toRows)
private def box17503_14_gram783_run0 : Option (Grid 11) := box17503_14_gram783_run0Rows.map Grid.ofRows
private theorem box17503_14_gram783_run0_eq : (box17503_14_gram781_right.bind (run row17503Orientation.signs 8 0x812082102176619491a2648272a1648042802180612082a5a2858692605292a182a050a882a5a285a08282a1a081)) = box17503_14_gram783_run0 := by decide +kernel

private def box17503_14_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram783_run0.bind (run row17503Orientation.signs 8 0x812082102176619491a2648272a1648042802180612082a5a28586926052))).map Grid.toRows)
private def box17503_14_gram783_run8 : Option (Grid 11) := box17503_14_gram783_run8Rows.map Grid.ofRows
private theorem box17503_14_gram783_run8_eq : (box17503_14_gram783_run0.bind (run row17503Orientation.signs 8 0x812082102176619491a2648272a1648042802180612082a5a28586926052)) = box17503_14_gram783_run8 := by decide +kernel

private def box17503_14_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram783_run8.bind (run row17503Orientation.signs 7 0x812082102176619491a2648272a1))).map Grid.toRows)
private def box17503_14_gram783_run16 : Option (Grid 11) := box17503_14_gram783_run16Rows.map Grid.ofRows
private theorem box17503_14_gram783_run16_eq : (box17503_14_gram783_run8.bind (run row17503Orientation.signs 7 0x812082102176619491a2648272a1)) = box17503_14_gram783_run16 := by decide +kernel

private theorem box17503_14_gram783_run : box17503_14_gram781_right.bind (run row17503Orientation.signs 23 0x812082102176619491a2648272a1648042802180612082a5a2858692605292a182a050a882a5a285a08282a1a081) = box17503_14_gram783_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x812082102176619491a2648272a1648042802180612082a5a2858692605292a182a050a882a5a285a08282a1a081 box17503_14_gram783_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x812082102176619491a2648272a1648042802180612082a5a28586926052 box17503_14_gram783_run8_eq (box17503_14_gram783_run16_eq))

def box17503_14_gram783 : Tree 11 := .close 23 0x812082102176619491a2648272a1648042802180612082a5a2858692605292a182a050a882a5a285a08282a1a081
private theorem box17503_14_gram783_checked : box17503_14_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram781_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram783_run (by decide +kernel)

def box17503_14_gram781 : Tree 11 := .split 5 0xa2858254428084a1a041 8 10 (-163680793849423) box17503_14_gram782 box17503_14_gram783
private theorem box17503_14_gram781_checked : box17503_14_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram780_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram781_run box17503_14_gram781_left_eq box17503_14_gram781_right_eq box17503_14_gram782_checked box17503_14_gram783_checked

private def box17503_14_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram780_right.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081428053a891a891a495a384a1a081a321))).map Grid.toRows)
private def box17503_14_gram784_run0 : Option (Grid 11) := box17503_14_gram784_run0Rows.map Grid.ofRows
private theorem box17503_14_gram784_run0_eq : (box17503_14_gram780_right.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081428053a891a891a495a384a1a081a321)) = box17503_14_gram784_run0 := by decide +kernel

private def box17503_14_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run0.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081))).map Grid.toRows)
private def box17503_14_gram784_run8 : Option (Grid 11) := box17503_14_gram784_run8Rows.map Grid.ofRows
private theorem box17503_14_gram784_run8_eq : (box17503_14_gram784_run0.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081)) = box17503_14_gram784_run8 := by decide +kernel

private def box17503_14_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run8.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285))).map Grid.toRows)
private def box17503_14_gram784_run16 : Option (Grid 11) := box17503_14_gram784_run16Rows.map Grid.ofRows
private theorem box17503_14_gram784_run16_eq : (box17503_14_gram784_run8.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285)) = box17503_14_gram784_run16 := by decide +kernel

private def box17503_14_gram784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run16.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a14381))).map Grid.toRows)
private def box17503_14_gram784_run24 : Option (Grid 11) := box17503_14_gram784_run24Rows.map Grid.ofRows
private theorem box17503_14_gram784_run24_eq : (box17503_14_gram784_run16.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a14381)) = box17503_14_gram784_run24 := by decide +kernel

private def box17503_14_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run24.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5))).map Grid.toRows)
private def box17503_14_gram784_run32 : Option (Grid 11) := box17503_14_gram784_run32Rows.map Grid.ofRows
private theorem box17503_14_gram784_run32_eq : (box17503_14_gram784_run24.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5)) = box17503_14_gram784_run32 := by decide +kernel

private def box17503_14_gram784_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run32.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452))).map Grid.toRows)
private def box17503_14_gram784_run40 : Option (Grid 11) := box17503_14_gram784_run40Rows.map Grid.ofRows
private theorem box17503_14_gram784_run40_eq : (box17503_14_gram784_run32.bind (run row17503Orientation.signs 8 0x60926082906292a1608186212180824021a9429682a5a285619486926452)) = box17503_14_gram784_run40 := by decide +kernel

private def box17503_14_gram784_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram784_run40.bind (run row17503Orientation.signs 7 0x60926082906292a1608186212180))).map Grid.toRows)
private def box17503_14_gram784_run48 : Option (Grid 11) := box17503_14_gram784_run48Rows.map Grid.ofRows
private theorem box17503_14_gram784_run48_eq : (box17503_14_gram784_run40.bind (run row17503Orientation.signs 7 0x60926082906292a1608186212180)) = box17503_14_gram784_run48 := by decide +kernel

private theorem box17503_14_gram784_run : box17503_14_gram780_right.bind (run row17503Orientation.signs 55 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081428053a891a891a495a384a1a081a321) = box17503_14_gram784_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081428053a891a891a495a384a1a081a321 box17503_14_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081 box17503_14_gram784_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285 box17503_14_gram784_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a14381 box17503_14_gram784_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5 box17503_14_gram784_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x60926082906292a1608186212180824021a9429682a5a285619486926452 box17503_14_gram784_run40_eq (box17503_14_gram784_run48_eq))))))

def box17503_14_gram784 : Tree 11 := .close 55 0x60926082906292a1608186212180824021a9429682a5a285619486926452615292a14280218082405198429682a5a285825495a354a36592645292a143814081a3218490a9804280218082a5a285825495a354a3659292a1938143819081428053a891a891a495a384a1a081a321
private theorem box17503_14_gram784_checked : box17503_14_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram784_run (by decide +kernel)

def box17503_14_gram780 : Tree 11 := .split 31 0x82a5a385a285825454a293a853a8429692a1a3214280218064a982a5a385a28582548490a98042804210321093819081218053a891a884a1a08140818031 1 10 (139024183135517) box17503_14_gram781 box17503_14_gram784
private theorem box17503_14_gram780_checked : box17503_14_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram778_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram780_run box17503_14_gram780_left_eq box17503_14_gram780_right_eq box17503_14_gram781_checked box17503_14_gram784_checked

def box17503_14_gram778 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram779 box17503_14_gram780
private theorem box17503_14_gram778_checked : box17503_14_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram774_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram778_run box17503_14_gram778_left_eq box17503_14_gram778_right_eq box17503_14_gram779_checked box17503_14_gram780_checked

def box17503_14_gram774 : Tree 11 := .split 5 0xa0419041408191a484a1 8 10 (-176009099206376) box17503_14_gram775 box17503_14_gram778
private theorem box17503_14_gram774_checked : box17503_14_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram766_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram774_run box17503_14_gram774_left_eq box17503_14_gram774_right_eq box17503_14_gram775_checked box17503_14_gram778_checked

def box17503_14_gram766 : Tree 11 := .split 1 0x8031 1 10 (126695877778564) box17503_14_gram767 box17503_14_gram774
private theorem box17503_14_gram766_checked : box17503_14_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram756_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram766_run box17503_14_gram766_left_eq box17503_14_gram766_right_eq box17503_14_gram767_checked box17503_14_gram774_checked

def box17503_14_gram756 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a28582a5 1 8 (56924552795319) box17503_14_gram757 box17503_14_gram766
theorem box17503_14_gram756_checked : box17503_14_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram755_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram756_run box17503_14_gram756_left_eq box17503_14_gram756_right_eq box17503_14_gram757_checked box17503_14_gram766_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

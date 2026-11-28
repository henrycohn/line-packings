module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram582_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram583_run0 : Option (Grid 11) := box17503_0_gram583_run0Rows.map Grid.ofRows
private theorem box17503_0_gram583_run0_eq : (box17503_0_gram582_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram583_run0 := by decide +kernel

private theorem box17503_0_gram583_run : box17503_0_gram582_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram583_run0 :=
  box17503_0_gram583_run0_eq

private def box17503_0_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram583_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram583_left : Option (Grid 11) := box17503_0_gram583_leftRows.map Grid.ofRows
private theorem box17503_0_gram583_left_eq : splitChild? row17503Orientation.signs box17503_0_gram583_run0 0 0 1 10 (116609310415177) false = box17503_0_gram583_left := by decide +kernel

private def box17503_0_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram583_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram583_right : Option (Grid 11) := box17503_0_gram583_rightRows.map Grid.ofRows
private theorem box17503_0_gram583_right_eq : splitChild? row17503Orientation.signs box17503_0_gram583_run0 0 0 1 10 (116609310415177) true = box17503_0_gram583_right := by decide +kernel

private def box17503_0_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram583_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram584_run0 : Option (Grid 11) := box17503_0_gram584_run0Rows.map Grid.ofRows
private theorem box17503_0_gram584_run0_eq : (box17503_0_gram583_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram584_run0 := by decide +kernel

private theorem box17503_0_gram584_run : box17503_0_gram583_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram584_run0 :=
  box17503_0_gram584_run0_eq

private def box17503_0_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram584_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram584_left : Option (Grid 11) := box17503_0_gram584_leftRows.map Grid.ofRows
private theorem box17503_0_gram584_left_eq : splitChild? row17503Orientation.signs box17503_0_gram584_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram584_left := by decide +kernel

private def box17503_0_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram584_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram584_right : Option (Grid 11) := box17503_0_gram584_rightRows.map Grid.ofRows
private theorem box17503_0_gram584_right_eq : splitChild? row17503Orientation.signs box17503_0_gram584_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram584_right := by decide +kernel

private def box17503_0_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram584_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_0_gram585_run0 : Option (Grid 11) := box17503_0_gram585_run0Rows.map Grid.ofRows
private theorem box17503_0_gram585_run0_eq : (box17503_0_gram584_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_0_gram585_run0 := by decide +kernel

private theorem box17503_0_gram585_run : box17503_0_gram584_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_0_gram585_run0 :=
  box17503_0_gram585_run0_eq

private def box17503_0_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram585_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram585_left : Option (Grid 11) := box17503_0_gram585_leftRows.map Grid.ofRows
private theorem box17503_0_gram585_left_eq : splitChild? row17503Orientation.signs box17503_0_gram585_run0 0 0 1 8 (119229662738392) false = box17503_0_gram585_left := by decide +kernel

private def box17503_0_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram585_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram585_right : Option (Grid 11) := box17503_0_gram585_rightRows.map Grid.ofRows
private theorem box17503_0_gram585_right_eq : splitChild? row17503Orientation.signs box17503_0_gram585_run0 0 0 1 8 (119229662738392) true = box17503_0_gram585_right := by decide +kernel

private def box17503_0_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram585_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_0_gram586_run0 : Option (Grid 11) := box17503_0_gram586_run0Rows.map Grid.ofRows
private theorem box17503_0_gram586_run0_eq : (box17503_0_gram585_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_0_gram586_run0 := by decide +kernel

private theorem box17503_0_gram586_run : box17503_0_gram585_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_0_gram586_run0 :=
  box17503_0_gram586_run0_eq

def box17503_0_gram586 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_0_gram586_checked : box17503_0_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram586_run (by decide +kernel)

private def box17503_0_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram585_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a075a851a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram587_run0 : Option (Grid 11) := box17503_0_gram587_run0Rows.map Grid.ofRows
private theorem box17503_0_gram587_run0_eq : (box17503_0_gram585_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a075a851a887a3518384a1a381a0818031)) = box17503_0_gram587_run0 := by decide +kernel

private def box17503_0_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram587_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a0))).map Grid.toRows)
private def box17503_0_gram587_run8 : Option (Grid 11) := box17503_0_gram587_run8Rows.map Grid.ofRows
private theorem box17503_0_gram587_run8_eq : (box17503_0_gram587_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a0)) = box17503_0_gram587_run8 := by decide +kernel

private def box17503_0_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram587_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a197817481))).map Grid.toRows)
private def box17503_0_gram587_run16 : Option (Grid 11) := box17503_0_gram587_run16Rows.map Grid.ofRows
private theorem box17503_0_gram587_run16_eq : (box17503_0_gram587_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a197817481)) = box17503_0_gram587_run16 := by decide +kernel

private def box17503_0_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram587_run16.bind (run row17503Orientation.signs 2 0x21a99276))).map Grid.toRows)
private def box17503_0_gram587_run24 : Option (Grid 11) := box17503_0_gram587_run24Rows.map Grid.ofRows
private theorem box17503_0_gram587_run24_eq : (box17503_0_gram587_run16.bind (run row17503Orientation.signs 2 0x21a99276)) = box17503_0_gram587_run24 := by decide +kernel

private theorem box17503_0_gram587_run : box17503_0_gram585_right.bind (run row17503Orientation.signs 26 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a075a851a887a3518384a1a381a0818031) = box17503_0_gram587_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a075a851a887a3518384a1a381a0818031 box17503_0_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a0 box17503_0_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a99276a28572859184a97475a174a197817481 box17503_0_gram587_run16_eq (box17503_0_gram587_run24_eq)))

def box17503_0_gram587 : Tree 11 := .close 26 0x21a99276a28572859184a97475a174a19781748184a082a0a087718387a14081a25184a075a851a887a3518384a1a381a0818031
private theorem box17503_0_gram587_checked : box17503_0_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram587_run (by decide +kernel)

def box17503_0_gram585 : Tree 11 := .split 3 0x53a8a083a381 1 8 (119229662738392) box17503_0_gram586 box17503_0_gram587
private theorem box17503_0_gram585_checked : box17503_0_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram584_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram585_run box17503_0_gram585_left_eq box17503_0_gram585_right_eq box17503_0_gram586_checked box17503_0_gram587_checked

private def box17503_0_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram584_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a870a85183a08153a8a083a381))).map Grid.toRows)
private def box17503_0_gram588_run0 : Option (Grid 11) := box17503_0_gram588_run0Rows.map Grid.ofRows
private theorem box17503_0_gram588_run0_eq : (box17503_0_gram584_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a870a85183a08153a8a083a381)) = box17503_0_gram588_run0 := by decide +kernel

private def box17503_0_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram588_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1))).map Grid.toRows)
private def box17503_0_gram588_run8 : Option (Grid 11) := box17503_0_gram588_run8Rows.map Grid.ofRows
private theorem box17503_0_gram588_run8_eq : (box17503_0_gram588_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1)) = box17503_0_gram588_run8 := by decide +kernel

private def box17503_0_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram588_run8.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1))).map Grid.toRows)
private def box17503_0_gram588_run16 : Option (Grid 11) := box17503_0_gram588_run16Rows.map Grid.ofRows
private theorem box17503_0_gram588_run16_eq : (box17503_0_gram588_run8.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1)) = box17503_0_gram588_run16 := by decide +kernel

private theorem box17503_0_gram588_run : box17503_0_gram584_right.bind (run row17503Orientation.signs 24 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a870a85183a08153a8a083a381) = box17503_0_gram588_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a870a85183a08153a8a083a381 box17503_0_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1 box17503_0_gram588_run8_eq (box17503_0_gram588_run16_eq))

private def box17503_0_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram588_run16 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram588_left : Option (Grid 11) := box17503_0_gram588_leftRows.map Grid.ofRows
private theorem box17503_0_gram588_left_eq : splitChild? row17503Orientation.signs box17503_0_gram588_run16 0 0 1 8 (119229662738392) false = box17503_0_gram588_left := by decide +kernel

private def box17503_0_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram588_run16 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram588_right : Option (Grid 11) := box17503_0_gram588_rightRows.map Grid.ofRows
private theorem box17503_0_gram588_right_eq : splitChild? row17503Orientation.signs box17503_0_gram588_run16 0 0 1 8 (119229662738392) true = box17503_0_gram588_right := by decide +kernel

private def box17503_0_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram588_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_0_gram589_run0 : Option (Grid 11) := box17503_0_gram589_run0Rows.map Grid.ofRows
private theorem box17503_0_gram589_run0_eq : (box17503_0_gram588_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_0_gram589_run0 := by decide +kernel

private theorem box17503_0_gram589_run : box17503_0_gram588_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_0_gram589_run0 :=
  box17503_0_gram589_run0_eq

def box17503_0_gram589 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_0_gram589_checked : box17503_0_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram589_run (by decide +kernel)

private def box17503_0_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram588_right.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a087a285918487a384a182a1a3818031))).map Grid.toRows)
private def box17503_0_gram590_run0 : Option (Grid 11) := box17503_0_gram590_run0Rows.map Grid.ofRows
private theorem box17503_0_gram590_run0_eq : (box17503_0_gram588_right.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a087a285918487a384a182a1a3818031)) = box17503_0_gram590_run0 := by decide +kernel

private def box17503_0_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram590_run0.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8))).map Grid.toRows)
private def box17503_0_gram590_run8 : Option (Grid 11) := box17503_0_gram590_run8Rows.map Grid.ofRows
private theorem box17503_0_gram590_run8_eq : (box17503_0_gram590_run0.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8)) = box17503_0_gram590_run8 := by decide +kernel

private def box17503_0_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram590_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a1))).map Grid.toRows)
private def box17503_0_gram590_run16 : Option (Grid 11) := box17503_0_gram590_run16Rows.map Grid.ofRows
private theorem box17503_0_gram590_run16_eq : (box17503_0_gram590_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a1)) = box17503_0_gram590_run16 := by decide +kernel

private def box17503_0_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram590_run16.bind (run row17503Orientation.signs 2 0x721021a9))).map Grid.toRows)
private def box17503_0_gram590_run24 : Option (Grid 11) := box17503_0_gram590_run24Rows.map Grid.ofRows
private theorem box17503_0_gram590_run24_eq : (box17503_0_gram590_run16.bind (run row17503Orientation.signs 2 0x721021a9)) = box17503_0_gram590_run24 := by decide +kernel

private theorem box17503_0_gram590_run : box17503_0_gram588_right.bind (run row17503Orientation.signs 26 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a087a285918487a384a182a1a3818031) = box17503_0_gram590_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a087a285918487a384a182a1a3818031 box17503_0_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8 box17503_0_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x721021a99276a2857285a9747183708387a175a1 box17503_0_gram590_run16_eq (box17503_0_gram590_run24_eq)))

def box17503_0_gram590 : Tree 11 := .close 26 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a087a285918487a384a182a1a3818031
private theorem box17503_0_gram590_checked : box17503_0_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram588_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram590_run (by decide +kernel)

def box17503_0_gram588 : Tree 11 := .split 24 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a870a85183a08153a8a083a381 1 8 (119229662738392) box17503_0_gram589 box17503_0_gram590
private theorem box17503_0_gram588_checked : box17503_0_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram584_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram588_run box17503_0_gram588_left_eq box17503_0_gram588_right_eq box17503_0_gram589_checked box17503_0_gram590_checked

def box17503_0_gram584 : Tree 11 := .split 1 0xa371 8 10 (-64583784694398) box17503_0_gram585 box17503_0_gram588
private theorem box17503_0_gram584_checked : box17503_0_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram583_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram584_run box17503_0_gram584_left_eq box17503_0_gram584_right_eq box17503_0_gram585_checked box17503_0_gram588_checked

private def box17503_0_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram583_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_0_gram591_run0 : Option (Grid 11) := box17503_0_gram591_run0Rows.map Grid.ofRows
private theorem box17503_0_gram591_run0_eq : (box17503_0_gram583_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_0_gram591_run0 := by decide +kernel

private theorem box17503_0_gram591_run : box17503_0_gram583_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_0_gram591_run0 :=
  box17503_0_gram591_run0_eq

private def box17503_0_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram591_left : Option (Grid 11) := box17503_0_gram591_leftRows.map Grid.ofRows
private theorem box17503_0_gram591_left_eq : splitChild? row17503Orientation.signs box17503_0_gram591_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram591_left := by decide +kernel

private def box17503_0_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram591_right : Option (Grid 11) := box17503_0_gram591_rightRows.map Grid.ofRows
private theorem box17503_0_gram591_right_eq : splitChild? row17503Orientation.signs box17503_0_gram591_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram591_right := by decide +kernel

private theorem box17503_0_gram592_run : box17503_0_gram591_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram591_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram591_left

private def box17503_0_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_left 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram592_left : Option (Grid 11) := box17503_0_gram592_leftRows.map Grid.ofRows
private theorem box17503_0_gram592_left_eq : splitChild? row17503Orientation.signs box17503_0_gram591_left 0 0 1 8 (119229662738392) false = box17503_0_gram592_left := by decide +kernel

private def box17503_0_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_left 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram592_right : Option (Grid 11) := box17503_0_gram592_rightRows.map Grid.ofRows
private theorem box17503_0_gram592_right_eq : splitChild? row17503Orientation.signs box17503_0_gram591_left 0 0 1 8 (119229662738392) true = box17503_0_gram592_right := by decide +kernel

private def box17503_0_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram592_left.bind (run row17503Orientation.signs 8 0x9381918484a04081904184a051a050a8918484a1a081408187318031))).map Grid.toRows)
private def box17503_0_gram593_run0 : Option (Grid 11) := box17503_0_gram593_run0Rows.map Grid.ofRows
private theorem box17503_0_gram593_run0_eq : (box17503_0_gram592_left.bind (run row17503Orientation.signs 8 0x9381918484a04081904184a051a050a8918484a1a081408187318031)) = box17503_0_gram593_run0 := by decide +kernel

private def box17503_0_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram593_run0.bind (run row17503Orientation.signs 6 0x9381918484a04081904184a0))).map Grid.toRows)
private def box17503_0_gram593_run8 : Option (Grid 11) := box17503_0_gram593_run8Rows.map Grid.ofRows
private theorem box17503_0_gram593_run8_eq : (box17503_0_gram593_run0.bind (run row17503Orientation.signs 6 0x9381918484a04081904184a0)) = box17503_0_gram593_run8 := by decide +kernel

private theorem box17503_0_gram593_run : box17503_0_gram592_left.bind (run row17503Orientation.signs 14 0x9381918484a04081904184a051a050a8918484a1a081408187318031) = box17503_0_gram593_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9381918484a04081904184a051a050a8918484a1a081408187318031 box17503_0_gram593_run0_eq (box17503_0_gram593_run8_eq)

private def box17503_0_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram593_run8 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram593_left : Option (Grid 11) := box17503_0_gram593_leftRows.map Grid.ofRows
private theorem box17503_0_gram593_left_eq : splitChild? row17503Orientation.signs box17503_0_gram593_run8 0 0 1 10 (129615691845372) false = box17503_0_gram593_left := by decide +kernel

private def box17503_0_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram593_run8 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram593_right : Option (Grid 11) := box17503_0_gram593_rightRows.map Grid.ofRows
private theorem box17503_0_gram593_right_eq : splitChild? row17503Orientation.signs box17503_0_gram593_run8 0 0 1 10 (129615691845372) true = box17503_0_gram593_right := by decide +kernel

private def box17503_0_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram593_left.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a075a871a851a870a887a3a381a081a371))).map Grid.toRows)
private def box17503_0_gram594_run0 : Option (Grid 11) := box17503_0_gram594_run0Rows.map Grid.ofRows
private theorem box17503_0_gram594_run0_eq : (box17503_0_gram593_left.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a075a871a851a870a887a3a381a081a371)) = box17503_0_gram594_run0 := by decide +kernel

private def box17503_0_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram594_run0.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a0))).map Grid.toRows)
private def box17503_0_gram594_run8 : Option (Grid 11) := box17503_0_gram594_run8Rows.map Grid.ofRows
private theorem box17503_0_gram594_run8_eq : (box17503_0_gram594_run0.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a0)) = box17503_0_gram594_run8 := by decide +kernel

private def box17503_0_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram594_run8.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084))).map Grid.toRows)
private def box17503_0_gram594_run16 : Option (Grid 11) := box17503_0_gram594_run16Rows.map Grid.ofRows
private theorem box17503_0_gram594_run16_eq : (box17503_0_gram594_run8.bind (run row17503Orientation.signs 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084)) = box17503_0_gram594_run16 := by decide +kernel

private def box17503_0_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram594_run16.bind (run row17503Orientation.signs 8 0x90626052657192313270215072306120))).map Grid.toRows)
private def box17503_0_gram594_run24 : Option (Grid 11) := box17503_0_gram594_run24Rows.map Grid.ofRows
private theorem box17503_0_gram594_run24_eq : (box17503_0_gram594_run16.bind (run row17503Orientation.signs 8 0x90626052657192313270215072306120)) = box17503_0_gram594_run24 := by decide +kernel

private theorem box17503_0_gram594_run : box17503_0_gram593_left.bind (run row17503Orientation.signs 32 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a075a871a851a870a887a3a381a081a371) = box17503_0_gram594_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a075a871a851a870a887a3a381a081a371 box17503_0_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a0 box17503_0_gram594_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605265719231327021507230612075a870a850a861985187a08791849084 box17503_0_gram594_run16_eq (box17503_0_gram594_run24_eq)))

def box17503_0_gram594 : Tree 11 := .close 32 0x9062605265719231327021507230612075a870a850a861985187a08791849084607350a2605287a175a14081a25184a075a871a851a870a887a3a381a081a371
private theorem box17503_0_gram594_checked : box17503_0_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram594_run (by decide +kernel)

private def box17503_0_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram593_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a851879184718387a175a184a075a851a887a3a381a041))).map Grid.toRows)
private def box17503_0_gram595_run0 : Option (Grid 11) := box17503_0_gram595_run0Rows.map Grid.ofRows
private theorem box17503_0_gram595_run0_eq : (box17503_0_gram593_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a851879184718387a175a184a075a851a887a3a381a041)) = box17503_0_gram595_run0 := by decide +kernel

private def box17503_0_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram595_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a8518791847183))).map Grid.toRows)
private def box17503_0_gram595_run8 : Option (Grid 11) := box17503_0_gram595_run8Rows.map Grid.ofRows
private theorem box17503_0_gram595_run8_eq : (box17503_0_gram595_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a8518791847183)) = box17503_0_gram595_run8 := by decide +kernel

private def box17503_0_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram595_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296))).map Grid.toRows)
private def box17503_0_gram595_run16 : Option (Grid 11) := box17503_0_gram595_run16Rows.map Grid.ofRows
private theorem box17503_0_gram595_run16_eq : (box17503_0_gram595_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296)) = box17503_0_gram595_run16 := by decide +kernel

private theorem box17503_0_gram595_run : box17503_0_gram593_right.bind (run row17503Orientation.signs 21 0x93212130321021977296927697817251923175a851879184718387a175a184a075a851a887a3a381a041) = box17503_0_gram595_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93212130321021977296927697817251923175a851879184718387a175a184a075a851a887a3a381a041 box17503_0_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021977296927697817251923175a8518791847183 box17503_0_gram595_run8_eq (box17503_0_gram595_run16_eq))

def box17503_0_gram595 : Tree 11 := .close 21 0x93212130321021977296927697817251923175a851879184718387a175a184a075a851a887a3a381a041
private theorem box17503_0_gram595_checked : box17503_0_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram595_run (by decide +kernel)

def box17503_0_gram593 : Tree 11 := .split 14 0x9381918484a04081904184a051a050a8918484a1a081408187318031 1 10 (129615691845372) box17503_0_gram594 box17503_0_gram595
private theorem box17503_0_gram593_checked : box17503_0_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram592_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram593_run box17503_0_gram593_left_eq box17503_0_gram593_right_eq box17503_0_gram594_checked box17503_0_gram595_checked

private def box17503_0_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram592_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_0_gram596_run0 : Option (Grid 11) := box17503_0_gram596_run0Rows.map Grid.ofRows
private theorem box17503_0_gram596_run0_eq : (box17503_0_gram592_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_0_gram596_run0 := by decide +kernel

private theorem box17503_0_gram596_run : box17503_0_gram592_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_0_gram596_run0 :=
  box17503_0_gram596_run0_eq

private def box17503_0_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram596_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram596_left : Option (Grid 11) := box17503_0_gram596_leftRows.map Grid.ofRows
private theorem box17503_0_gram596_left_eq : splitChild? row17503Orientation.signs box17503_0_gram596_run0 0 0 1 10 (129615691845372) false = box17503_0_gram596_left := by decide +kernel

private def box17503_0_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram596_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram596_right : Option (Grid 11) := box17503_0_gram596_rightRows.map Grid.ofRows
private theorem box17503_0_gram596_right_eq : splitChild? row17503Orientation.signs box17503_0_gram596_run0 0 0 1 10 (129615691845372) true = box17503_0_gram596_right := by decide +kernel

private def box17503_0_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram596_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081a25175a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_0_gram597_run0 : Option (Grid 11) := box17503_0_gram597_run0Rows.map Grid.ofRows
private theorem box17503_0_gram597_run0_eq : (box17503_0_gram596_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081a25175a851a887a384a1a381a081a371)) = box17503_0_gram597_run0 := by decide +kernel

private def box17503_0_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram597_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081))).map Grid.toRows)
private def box17503_0_gram597_run8 : Option (Grid 11) := box17503_0_gram597_run8Rows.map Grid.ofRows
private theorem box17503_0_gram597_run8_eq : (box17503_0_gram597_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081)) = box17503_0_gram597_run8 := by decide +kernel

private def box17503_0_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram597_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a197817481))).map Grid.toRows)
private def box17503_0_gram597_run16 : Option (Grid 11) := box17503_0_gram597_run16Rows.map Grid.ofRows
private theorem box17503_0_gram597_run16_eq : (box17503_0_gram597_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a197817481)) = box17503_0_gram597_run16 := by decide +kernel

private def box17503_0_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram597_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_0_gram597_run24 : Option (Grid 11) := box17503_0_gram597_run24Rows.map Grid.ofRows
private theorem box17503_0_gram597_run24_eq : (box17503_0_gram597_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_0_gram597_run24 := by decide +kernel

private theorem box17503_0_gram597_run : box17503_0_gram596_left.bind (run row17503Orientation.signs 27 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081a25175a851a887a384a1a381a081a371) = box17503_0_gram597_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081a25175a851a887a384a1a381a081a371 box17503_0_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081 box17503_0_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a28572859184a97475a174a197817481 box17503_0_gram597_run16_eq (box17503_0_gram597_run24_eq)))

def box17503_0_gram597 : Tree 11 := .close 27 0x312021a99276a28572859184a97475a174a19781748184a082a05187a087918487a175a14081a25175a851a887a384a1a381a081a371
private theorem box17503_0_gram597_checked : box17503_0_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram597_run (by decide +kernel)

private def box17503_0_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram596_right.bind (run row17503Orientation.signs 7 0xa251904151a891a451a4a371a041))).map Grid.toRows)
private def box17503_0_gram598_run0 : Option (Grid 11) := box17503_0_gram598_run0Rows.map Grid.ofRows
private theorem box17503_0_gram598_run0_eq : (box17503_0_gram596_right.bind (run row17503Orientation.signs 7 0xa251904151a891a451a4a371a041)) = box17503_0_gram598_run0 := by decide +kernel

private theorem box17503_0_gram598_run : box17503_0_gram596_right.bind (run row17503Orientation.signs 7 0xa251904151a891a451a4a371a041) = box17503_0_gram598_run0 :=
  box17503_0_gram598_run0_eq

private def box17503_0_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram598_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram598_left : Option (Grid 11) := box17503_0_gram598_leftRows.map Grid.ofRows
private theorem box17503_0_gram598_left_eq : splitChild? row17503Orientation.signs box17503_0_gram598_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram598_left := by decide +kernel

private def box17503_0_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram598_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram598_right : Option (Grid 11) := box17503_0_gram598_rightRows.map Grid.ofRows
private theorem box17503_0_gram598_right_eq : splitChild? row17503Orientation.signs box17503_0_gram598_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram598_right := by decide +kernel

private def box17503_0_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram598_left.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a251215075a853a851a850a8918487a384a1a381))).map Grid.toRows)
private def box17503_0_gram599_run0 : Option (Grid 11) := box17503_0_gram599_run0Rows.map Grid.ofRows
private theorem box17503_0_gram599_run0_eq : (box17503_0_gram598_left.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a251215075a853a851a850a8918487a384a1a381)) = box17503_0_gram599_run0 := by decide +kernel

private def box17503_0_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram599_run0.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a2512150))).map Grid.toRows)
private def box17503_0_gram599_run8 : Option (Grid 11) := box17503_0_gram599_run8Rows.map Grid.ofRows
private theorem box17503_0_gram599_run8_eq : (box17503_0_gram599_run0.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a2512150)) = box17503_0_gram599_run8 := by decide +kernel

private def box17503_0_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram599_run8.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a9859543))).map Grid.toRows)
private def box17503_0_gram599_run16 : Option (Grid 11) := box17503_0_gram599_run16Rows.map Grid.ofRows
private theorem box17503_0_gram599_run16_eq : (box17503_0_gram599_run8.bind (run row17503Orientation.signs 8 0x5042429882a772969276a285928597a474a174817251425182a0a9859543)) = box17503_0_gram599_run16 := by decide +kernel

private def box17503_0_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram599_run16.bind (run row17503Orientation.signs 7 0x5042429882a772969276a2859285))).map Grid.toRows)
private def box17503_0_gram599_run24 : Option (Grid 11) := box17503_0_gram599_run24Rows.map Grid.ofRows
private theorem box17503_0_gram599_run24_eq : (box17503_0_gram599_run16.bind (run row17503Orientation.signs 7 0x5042429882a772969276a2859285)) = box17503_0_gram599_run24 := by decide +kernel

private theorem box17503_0_gram599_run : box17503_0_gram598_left.bind (run row17503Orientation.signs 31 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a251215075a853a851a850a8918487a384a1a381) = box17503_0_gram599_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a251215075a853a851a850a8918487a384a1a381 box17503_0_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a2512150 box17503_0_gram599_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x5042429882a772969276a285928597a474a174817251425182a0a9859543 box17503_0_gram599_run16_eq (box17503_0_gram599_run24_eq)))

def box17503_0_gram599 : Tree 11 := .close 31 0x5042429882a772969276a285928597a474a174817251425182a0a985954387a175a154a1938143814081a251215075a853a851a850a8918487a384a1a381
private theorem box17503_0_gram599_checked : box17503_0_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram598_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram599_run (by decide +kernel)

private def box17503_0_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram598_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a08182a0))).map Grid.toRows)
private def box17503_0_gram600_run0 : Option (Grid 11) := box17503_0_gram600_run0Rows.map Grid.ofRows
private theorem box17503_0_gram600_run0_eq : (box17503_0_gram598_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a08182a0)) = box17503_0_gram600_run0 := by decide +kernel

private def box17503_0_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram600_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a8))).map Grid.toRows)
private def box17503_0_gram600_run8 : Option (Grid 11) := box17503_0_gram600_run8Rows.map Grid.ofRows
private theorem box17503_0_gram600_run8_eq : (box17503_0_gram600_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a8)) = box17503_0_gram600_run8 := by decide +kernel

private def box17503_0_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram600_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_0_gram600_run16 : Option (Grid 11) := box17503_0_gram600_run16Rows.map Grid.ofRows
private theorem box17503_0_gram600_run16_eq : (box17503_0_gram600_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_0_gram600_run16 := by decide +kernel

private theorem box17503_0_gram600_run : box17503_0_gram598_right.bind (run row17503Orientation.signs 17 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a08182a0) = box17503_0_gram600_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a08182a0 box17503_0_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a19381438182a053a8 box17503_0_gram600_run8_eq (box17503_0_gram600_run16_eq))

def box17503_0_gram600 : Tree 11 := .close 17 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a08182a0
private theorem box17503_0_gram600_checked : box17503_0_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram598_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram600_run (by decide +kernel)

def box17503_0_gram598 : Tree 11 := .split 7 0xa251904151a891a451a4a371a041 8 10 (-77590166124593) box17503_0_gram599 box17503_0_gram600
private theorem box17503_0_gram598_checked : box17503_0_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram598_run box17503_0_gram598_left_eq box17503_0_gram598_right_eq box17503_0_gram599_checked box17503_0_gram600_checked

def box17503_0_gram596 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (129615691845372) box17503_0_gram597 box17503_0_gram598
private theorem box17503_0_gram596_checked : box17503_0_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram592_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram596_run box17503_0_gram596_left_eq box17503_0_gram596_right_eq box17503_0_gram597_checked box17503_0_gram598_checked

def box17503_0_gram592 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram593 box17503_0_gram596
private theorem box17503_0_gram592_checked : box17503_0_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram591_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram592_run box17503_0_gram592_left_eq box17503_0_gram592_right_eq box17503_0_gram593_checked box17503_0_gram596_checked

private theorem box17503_0_gram601_run : box17503_0_gram591_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram591_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram591_right

private def box17503_0_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram601_left : Option (Grid 11) := box17503_0_gram601_leftRows.map Grid.ofRows
private theorem box17503_0_gram601_left_eq : splitChild? row17503Orientation.signs box17503_0_gram591_right 0 0 1 8 (119229662738392) false = box17503_0_gram601_left := by decide +kernel

private def box17503_0_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram591_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram601_right : Option (Grid 11) := box17503_0_gram601_rightRows.map Grid.ofRows
private theorem box17503_0_gram601_right_eq : splitChild? row17503Orientation.signs box17503_0_gram591_right 0 0 1 8 (119229662738392) true = box17503_0_gram601_right := by decide +kernel

private def box17503_0_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram601_left.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a0431091844381408184a050a840a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram602_run0 : Option (Grid 11) := box17503_0_gram602_run0Rows.map Grid.ofRows
private theorem box17503_0_gram602_run0_eq : (box17503_0_gram601_left.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a0431091844381408184a050a840a1a381a0818031)) = box17503_0_gram602_run0 := by decide +kernel

private def box17503_0_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram602_run0.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a043109184))).map Grid.toRows)
private def box17503_0_gram602_run8 : Option (Grid 11) := box17503_0_gram602_run8Rows.map Grid.ofRows
private theorem box17503_0_gram602_run8_eq : (box17503_0_gram602_run0.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a043109184)) = box17503_0_gram602_run8 := by decide +kernel

private def box17503_0_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram602_run8.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a34192319031))).map Grid.toRows)
private def box17503_0_gram602_run16 : Option (Grid 11) := box17503_0_gram602_run16Rows.map Grid.ofRows
private theorem box17503_0_gram602_run16_eq : (box17503_0_gram602_run8.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a34192319031)) = box17503_0_gram602_run16 := by decide +kernel

private def box17503_0_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram602_run16.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a1))).map Grid.toRows)
private def box17503_0_gram602_run24 : Option (Grid 11) := box17503_0_gram602_run24Rows.map Grid.ofRows
private theorem box17503_0_gram602_run24_eq : (box17503_0_gram602_run16.bind (run row17503Orientation.signs 8 0x80949052927184a09580729697a471a49184908474a1)) = box17503_0_gram602_run24 := by decide +kernel

private def box17503_0_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram602_run24.bind (run row17503Orientation.signs 3 0x809490529271))).map Grid.toRows)
private def box17503_0_gram602_run32 : Option (Grid 11) := box17503_0_gram602_run32Rows.map Grid.ofRows
private theorem box17503_0_gram602_run32_eq : (box17503_0_gram602_run24.bind (run row17503Orientation.signs 3 0x809490529271)) = box17503_0_gram602_run32 := by decide +kernel

private theorem box17503_0_gram602_run : box17503_0_gram601_left.bind (run row17503Orientation.signs 35 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a0431091844381408184a050a840a1a381a0818031) = box17503_0_gram602_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a0431091844381408184a050a840a1a381a0818031 box17503_0_gram602_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a043109184 box17503_0_gram602_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a34192319031 box17503_0_gram602_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052927184a09580729697a471a49184908474a1 box17503_0_gram602_run24_eq (box17503_0_gram602_run32_eq))))

def box17503_0_gram602 : Tree 11 := .close 35 0x80949052927184a09580729697a471a49184908474a17430431070a887a3a981a341923190314031431093814381403184a0431091844381408184a050a840a1a381a0818031
private theorem box17503_0_gram602_checked : box17503_0_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram601_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram602_run (by decide +kernel)

private def box17503_0_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram601_right.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a051a85183408153a884a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram603_run0 : Option (Grid 11) := box17503_0_gram603_run0Rows.map Grid.ofRows
private theorem box17503_0_gram603_run0_eq : (box17503_0_gram601_right.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a051a85183408153a884a1a381a0818031)) = box17503_0_gram603_run0 := by decide +kernel

private def box17503_0_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram603_run0.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a0))).map Grid.toRows)
private def box17503_0_gram603_run8 : Option (Grid 11) := box17503_0_gram603_run8Rows.map Grid.ofRows
private theorem box17503_0_gram603_run8_eq : (box17503_0_gram603_run0.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a0)) = box17503_0_gram603_run8 := by decide +kernel

private def box17503_0_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram603_run8.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0))).map Grid.toRows)
private def box17503_0_gram603_run16 : Option (Grid 11) := box17503_0_gram603_run16Rows.map Grid.ofRows
private theorem box17503_0_gram603_run16_eq : (box17503_0_gram603_run8.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0)) = box17503_0_gram603_run16 := by decide +kernel

private def box17503_0_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram603_run16.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582))).map Grid.toRows)
private def box17503_0_gram603_run24 : Option (Grid 11) := box17503_0_gram603_run24Rows.map Grid.ofRows
private theorem box17503_0_gram603_run24_eq : (box17503_0_gram603_run16.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582)) = box17503_0_gram603_run24 := by decide +kernel

private def box17503_0_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram603_run24.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a982865261529231))).map Grid.toRows)
private def box17503_0_gram603_run32 : Option (Grid 11) := box17503_0_gram603_run32Rows.map Grid.ofRows
private theorem box17503_0_gram603_run32_eq : (box17503_0_gram603_run24.bind (run row17503Orientation.signs 8 0x9271976172616198729691a49243a982865261529231)) = box17503_0_gram603_run32 := by decide +kernel

private def box17503_0_gram603_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram603_run32.bind (run row17503Orientation.signs 3 0x927197617261))).map Grid.toRows)
private def box17503_0_gram603_run40 : Option (Grid 11) := box17503_0_gram603_run40Rows.map Grid.ofRows
private theorem box17503_0_gram603_run40_eq : (box17503_0_gram603_run32.bind (run row17503Orientation.signs 3 0x927197617261)) = box17503_0_gram603_run40 := by decide +kernel

private theorem box17503_0_gram603_run : box17503_0_gram601_right.bind (run row17503Orientation.signs 43 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a051a85183408153a884a1a381a0818031) = box17503_0_gram603_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a051a85183408153a884a1a381a0818031 box17503_0_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a0 box17503_0_gram603_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0 box17503_0_gram603_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582 box17503_0_gram603_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9271976172616198729691a49243a982865261529231 box17503_0_gram603_run32_eq (box17503_0_gram603_run40_eq)))))

def box17503_0_gram603 : Tree 11 := .close 43 0x9271976172616198729691a49243a98286526152923182a042a021a0324032a84298a2856582865292a1a9819381438182a042a021a0a28582a0a285918482a04081a25184a051a85183408153a884a1a381a0818031
private theorem box17503_0_gram603_checked : box17503_0_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram601_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram603_run (by decide +kernel)

def box17503_0_gram601 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram602 box17503_0_gram603
private theorem box17503_0_gram601_checked : box17503_0_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram591_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram601_run box17503_0_gram601_left_eq box17503_0_gram601_right_eq box17503_0_gram602_checked box17503_0_gram603_checked

def box17503_0_gram591 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-64583784694398) box17503_0_gram592 box17503_0_gram601
private theorem box17503_0_gram591_checked : box17503_0_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram583_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram591_run box17503_0_gram591_left_eq box17503_0_gram591_right_eq box17503_0_gram592_checked box17503_0_gram601_checked

def box17503_0_gram583 : Tree 11 := .split 1 0x8031 1 10 (116609310415177) box17503_0_gram584 box17503_0_gram591
theorem box17503_0_gram583_checked : box17503_0_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram582_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram583_run box17503_0_gram583_left_eq box17503_0_gram583_right_eq box17503_0_gram584_checked box17503_0_gram591_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

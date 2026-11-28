module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1217_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_8_gram1259_run0 : Option (Grid 11) := box17503_8_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1259_run0_eq : (box17503_8_gram1217_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_8_gram1259_run0 := by decide +kernel

private theorem box17503_8_gram1259_run : box17503_8_gram1217_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_8_gram1259_run0 :=
  box17503_8_gram1259_run0_eq

private def box17503_8_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1259_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1259_left : Option (Grid 11) := box17503_8_gram1259_leftRows.map Grid.ofRows
private theorem box17503_8_gram1259_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1259_run0 0 0 1 8 (173611780115567) false = box17503_8_gram1259_left := by decide +kernel

private def box17503_8_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1259_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1259_right : Option (Grid 11) := box17503_8_gram1259_rightRows.map Grid.ofRows
private theorem box17503_8_gram1259_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1259_run0 0 0 1 8 (173611780115567) true = box17503_8_gram1259_right := by decide +kernel

private def box17503_8_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1259_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_8_gram1260_run0 : Option (Grid 11) := box17503_8_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1260_run0_eq : (box17503_8_gram1259_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_8_gram1260_run0 := by decide +kernel

private theorem box17503_8_gram1260_run : box17503_8_gram1259_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_8_gram1260_run0 :=
  box17503_8_gram1260_run0_eq

private def box17503_8_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1260_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1260_left : Option (Grid 11) := box17503_8_gram1260_leftRows.map Grid.ofRows
private theorem box17503_8_gram1260_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1260_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1260_left := by decide +kernel

private def box17503_8_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1260_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1260_right : Option (Grid 11) := box17503_8_gram1260_rightRows.map Grid.ofRows
private theorem box17503_8_gram1260_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1260_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1260_right := by decide +kernel

private def box17503_8_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1260_left.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381918484a1a081a371))).map Grid.toRows)
private def box17503_8_gram1261_run0 : Option (Grid 11) := box17503_8_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1261_run0_eq : (box17503_8_gram1260_left.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381918484a1a081a371)) = box17503_8_gram1261_run0 := by decide +kernel

private def box17503_8_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1261_run0.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_8_gram1261_run8 : Option (Grid 11) := box17503_8_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1261_run8_eq : (box17503_8_gram1261_run0.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_8_gram1261_run8 := by decide +kernel

private theorem box17503_8_gram1261_run : box17503_8_gram1260_left.bind (run row17503Orientation.signs 11 0x918393a8a9419183938191839381918484a1a081a371) = box17503_8_gram1261_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x918393a8a9419183938191839381918484a1a081a371 box17503_8_gram1261_run0_eq (box17503_8_gram1261_run8_eq)

private def box17503_8_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1261_run8 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1261_left : Option (Grid 11) := box17503_8_gram1261_leftRows.map Grid.ofRows
private theorem box17503_8_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1261_run8 0 0 8 10 (-8743795089182) false = box17503_8_gram1261_left := by decide +kernel

private def box17503_8_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1261_run8 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1261_right : Option (Grid 11) := box17503_8_gram1261_rightRows.map Grid.ofRows
private theorem box17503_8_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1261_run8 0 0 8 10 (-8743795089182) true = box17503_8_gram1261_right := by decide +kernel

private def box17503_8_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1261_left.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a575a1a25153a851a870a8a28587a3a381))).map Grid.toRows)
private def box17503_8_gram1262_run0 : Option (Grid 11) := box17503_8_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run0_eq : (box17503_8_gram1261_left.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a575a1a25153a851a870a8a28587a3a381)) = box17503_8_gram1262_run0 := by decide +kernel

private def box17503_8_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run0.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a5))).map Grid.toRows)
private def box17503_8_gram1262_run8 : Option (Grid 11) := box17503_8_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run8_eq : (box17503_8_gram1262_run0.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a5)) = box17503_8_gram1262_run8 := by decide +kernel

private def box17503_8_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run8.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a371))).map Grid.toRows)
private def box17503_8_gram1262_run16 : Option (Grid 11) := box17503_8_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run16_eq : (box17503_8_gram1262_run8.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a371)) = box17503_8_gram1262_run16 := by decide +kernel

private def box17503_8_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run16.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0))).map Grid.toRows)
private def box17503_8_gram1262_run24 : Option (Grid 11) := box17503_8_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run24_eq : (box17503_8_gram1262_run16.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0)) = box17503_8_gram1262_run24 := by decide +kernel

private def box17503_8_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run24.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0))).map Grid.toRows)
private def box17503_8_gram1262_run32 : Option (Grid 11) := box17503_8_gram1262_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run32_eq : (box17503_8_gram1262_run24.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0)) = box17503_8_gram1262_run32 := by decide +kernel

private def box17503_8_gram1262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run32.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a0))).map Grid.toRows)
private def box17503_8_gram1262_run40 : Option (Grid 11) := box17503_8_gram1262_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run40_eq : (box17503_8_gram1262_run32.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a0)) = box17503_8_gram1262_run40 := by decide +kernel

private def box17503_8_gram1262_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run40.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a0))).map Grid.toRows)
private def box17503_8_gram1262_run48 : Option (Grid 11) := box17503_8_gram1262_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run48_eq : (box17503_8_gram1262_run40.bind (run row17503Orientation.signs 8 0x409880949062923190313240213093a84298927672853285607282a042a0)) = box17503_8_gram1262_run48 := by decide +kernel

private def box17503_8_gram1262_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1262_run48.bind (run row17503Orientation.signs 7 0x4098809490629231903132402130))).map Grid.toRows)
private def box17503_8_gram1262_run56 : Option (Grid 11) := box17503_8_gram1262_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1262_run56_eq : (box17503_8_gram1262_run48.bind (run row17503Orientation.signs 7 0x4098809490629231903132402130)) = box17503_8_gram1262_run56 := by decide +kernel

private theorem box17503_8_gram1262_run : box17503_8_gram1261_left.bind (run row17503Orientation.signs 63 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a575a1a25153a851a870a8a28587a3a381) = box17503_8_gram1262_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a575a1a25153a851a870a8a28587a3a381 box17503_8_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a5 box17503_8_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a371 box17503_8_gram1262_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0 box17503_8_gram1262_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0 box17503_8_gram1262_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a0 box17503_8_gram1262_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x409880949062923190313240213093a84298927672853285607282a042a0 box17503_8_gram1262_run48_eq (box17503_8_gram1262_run56_eq)))))))

def box17503_8_gram1262 : Tree 11 := .close 63 0x409880949062923190313240213093a84298927672853285607282a042a07296a285978192717251a941923182a021307296a285328591839781923182a0213093a84398a28532859183a94182a0a285918484a082a0a087a28540a1a37182a075a893a871a870a8a08787a187a575a1a25153a851a870a8a28587a3a381
private theorem box17503_8_gram1262_checked : box17503_8_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1261_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1262_run (by decide +kernel)

private def box17503_8_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1261_right.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8918487a384a140a1a981a381a081a380))).map Grid.toRows)
private def box17503_8_gram1263_run0 : Option (Grid 11) := box17503_8_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1263_run0_eq : (box17503_8_gram1261_right.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8918487a384a140a1a981a381a081a380)) = box17503_8_gram1263_run0 := by decide +kernel

private def box17503_8_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1263_run0.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8))).map Grid.toRows)
private def box17503_8_gram1263_run8 : Option (Grid 11) := box17503_8_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1263_run8_eq : (box17503_8_gram1263_run0.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8)) = box17503_8_gram1263_run8 := by decide +kernel

private def box17503_8_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1263_run8.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184))).map Grid.toRows)
private def box17503_8_gram1263_run16 : Option (Grid 11) := box17503_8_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1263_run16_eq : (box17503_8_gram1263_run8.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184)) = box17503_8_gram1263_run16 := by decide +kernel

private def box17503_8_gram1263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1263_run16.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270))).map Grid.toRows)
private def box17503_8_gram1263_run24 : Option (Grid 11) := box17503_8_gram1263_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1263_run24_eq : (box17503_8_gram1263_run16.bind (run row17503Orientation.signs 8 0x9062603232919031213032102197729692769184978192717251923184a03270)) = box17503_8_gram1263_run24 := by decide +kernel

private def box17503_8_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1263_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321021977296))).map Grid.toRows)
private def box17503_8_gram1263_run32 : Option (Grid 11) := box17503_8_gram1263_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1263_run32_eq : (box17503_8_gram1263_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321021977296)) = box17503_8_gram1263_run32 := by decide +kernel

private theorem box17503_8_gram1263_run : box17503_8_gram1261_right.bind (run row17503Orientation.signs 40 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8918487a384a140a1a981a381a081a380) = box17503_8_gram1263_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8918487a384a140a1a981a381a081a380 box17503_8_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8 box17503_8_gram1263_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184 box17503_8_gram1263_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9062603232919031213032102197729692769184978192717251923184a03270 box17503_8_gram1263_run24_eq (box17503_8_gram1263_run32_eq))))

def box17503_8_gram1263 : Tree 11 := .close 40 0x9062603232919031213032102197729692769184978192717251923184a03270723075a893a871a870a8a387a0879184918387a17251a94184a075a893a851a8918487a384a140a1a981a381a081a380
private theorem box17503_8_gram1263_checked : box17503_8_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1261_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1263_run (by decide +kernel)

def box17503_8_gram1261 : Tree 11 := .split 11 0x918393a8a9419183938191839381918484a1a081a371 8 10 (-8743795089182) box17503_8_gram1262 box17503_8_gram1263
private theorem box17503_8_gram1261_checked : box17503_8_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1260_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1261_run box17503_8_gram1261_left_eq box17503_8_gram1261_right_eq box17503_8_gram1262_checked box17503_8_gram1263_checked

private def box17503_8_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1260_right.bind (run row17503Orientation.signs 5 0x938151a4918484a1a041))).map Grid.toRows)
private def box17503_8_gram1264_run0 : Option (Grid 11) := box17503_8_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1264_run0_eq : (box17503_8_gram1260_right.bind (run row17503Orientation.signs 5 0x938151a4918484a1a041)) = box17503_8_gram1264_run0 := by decide +kernel

private theorem box17503_8_gram1264_run : box17503_8_gram1260_right.bind (run row17503Orientation.signs 5 0x938151a4918484a1a041) = box17503_8_gram1264_run0 :=
  box17503_8_gram1264_run0_eq

private def box17503_8_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1264_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1264_left : Option (Grid 11) := box17503_8_gram1264_leftRows.map Grid.ofRows
private theorem box17503_8_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1264_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1264_left := by decide +kernel

private def box17503_8_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1264_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1264_right : Option (Grid 11) := box17503_8_gram1264_rightRows.map Grid.ofRows
private theorem box17503_8_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1264_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1264_right := by decide +kernel

private def box17503_8_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1264_left.bind (run row17503Orientation.signs 2 0xa2859183))).map Grid.toRows)
private def box17503_8_gram1265_run0 : Option (Grid 11) := box17503_8_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1265_run0_eq : (box17503_8_gram1264_left.bind (run row17503Orientation.signs 2 0xa2859183)) = box17503_8_gram1265_run0 := by decide +kernel

private theorem box17503_8_gram1265_run : box17503_8_gram1264_left.bind (run row17503Orientation.signs 2 0xa2859183) = box17503_8_gram1265_run0 :=
  box17503_8_gram1265_run0_eq

private def box17503_8_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1265_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1265_left : Option (Grid 11) := box17503_8_gram1265_leftRows.map Grid.ofRows
private theorem box17503_8_gram1265_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1265_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1265_left := by decide +kernel

private def box17503_8_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1265_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1265_right : Option (Grid 11) := box17503_8_gram1265_rightRows.map Grid.ofRows
private theorem box17503_8_gram1265_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1265_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1265_right := by decide +kernel

private def box17503_8_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1265_left.bind (run row17503Orientation.signs 8 0x409890766072729692859781958182a070a8918487a14081a251903184a051a887a3a381a08140818031))).map Grid.toRows)
private def box17503_8_gram1266_run0 : Option (Grid 11) := box17503_8_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1266_run0_eq : (box17503_8_gram1265_left.bind (run row17503Orientation.signs 8 0x409890766072729692859781958182a070a8918487a14081a251903184a051a887a3a381a08140818031)) = box17503_8_gram1266_run0 := by decide +kernel

private def box17503_8_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1266_run0.bind (run row17503Orientation.signs 8 0x409890766072729692859781958182a070a8918487a14081a251))).map Grid.toRows)
private def box17503_8_gram1266_run8 : Option (Grid 11) := box17503_8_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1266_run8_eq : (box17503_8_gram1266_run0.bind (run row17503Orientation.signs 8 0x409890766072729692859781958182a070a8918487a14081a251)) = box17503_8_gram1266_run8 := by decide +kernel

private def box17503_8_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1266_run8.bind (run row17503Orientation.signs 5 0x40989076607272969285))).map Grid.toRows)
private def box17503_8_gram1266_run16 : Option (Grid 11) := box17503_8_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1266_run16_eq : (box17503_8_gram1266_run8.bind (run row17503Orientation.signs 5 0x40989076607272969285)) = box17503_8_gram1266_run16 := by decide +kernel

private theorem box17503_8_gram1266_run : box17503_8_gram1265_left.bind (run row17503Orientation.signs 21 0x409890766072729692859781958182a070a8918487a14081a251903184a051a887a3a381a08140818031) = box17503_8_gram1266_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x409890766072729692859781958182a070a8918487a14081a251903184a051a887a3a381a08140818031 box17503_8_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x409890766072729692859781958182a070a8918487a14081a251 box17503_8_gram1266_run8_eq (box17503_8_gram1266_run16_eq))

def box17503_8_gram1266 : Tree 11 := .close 21 0x409890766072729692859781958182a070a8918487a14081a251903184a051a887a3a381a08140818031
private theorem box17503_8_gram1266_checked : box17503_8_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1265_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1266_run (by decide +kernel)

private def box17503_8_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1265_right.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a384a1a3814381a08190814081a9418031))).map Grid.toRows)
private def box17503_8_gram1267_run0 : Option (Grid 11) := box17503_8_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run0_eq : (box17503_8_gram1265_right.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a384a1a3814381a08190814081a9418031)) = box17503_8_gram1267_run0 := by decide +kernel

private def box17503_8_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1267_run0.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a3))).map Grid.toRows)
private def box17503_8_gram1267_run8 : Option (Grid 11) := box17503_8_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run8_eq : (box17503_8_gram1267_run0.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a3)) = box17503_8_gram1267_run8 := by decide +kernel

private def box17503_8_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1267_run8.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a1))).map Grid.toRows)
private def box17503_8_gram1267_run16 : Option (Grid 11) := box17503_8_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run16_eq : (box17503_8_gram1267_run8.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a1)) = box17503_8_gram1267_run16 := by decide +kernel

private def box17503_8_gram1267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1267_run16.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a0))).map Grid.toRows)
private def box17503_8_gram1267_run24 : Option (Grid 11) := box17503_8_gram1267_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run24_eq : (box17503_8_gram1267_run16.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a0)) = box17503_8_gram1267_run24 := by decide +kernel

private def box17503_8_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1267_run24.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a0))).map Grid.toRows)
private def box17503_8_gram1267_run32 : Option (Grid 11) := box17503_8_gram1267_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run32_eq : (box17503_8_gram1267_run24.bind (run row17503Orientation.signs 8 0x4098906292a890a8a285607282a07296a285928582a0)) = box17503_8_gram1267_run32 := by decide +kernel

private def box17503_8_gram1267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1267_run32.bind (run row17503Orientation.signs 3 0x4098906292a8))).map Grid.toRows)
private def box17503_8_gram1267_run40 : Option (Grid 11) := box17503_8_gram1267_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1267_run40_eq : (box17503_8_gram1267_run32.bind (run row17503Orientation.signs 3 0x4098906292a8)) = box17503_8_gram1267_run40 := by decide +kernel

private theorem box17503_8_gram1267_run : box17503_8_gram1265_right.bind (run row17503Orientation.signs 43 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a384a1a3814381a08190814081a9418031) = box17503_8_gram1267_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a384a1a3814381a08190814081a9418031 box17503_8_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a3 box17503_8_gram1267_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a1 box17503_8_gram1267_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a0 box17503_8_gram1267_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4098906292a890a8a285607282a07296a285928582a0 box17503_8_gram1267_run32_eq (box17503_8_gram1267_run40_eq)))))

def box17503_8_gram1267 : Tree 11 := .close 43 0x4098906292a890a8a285607282a07296a285928582a097a8a285a981a94182a0a285918382a093a8a285a94182a070a89183954387a154a1a25193a853a851a84398918487a384a1a3814381a08190814081a9418031
private theorem box17503_8_gram1267_checked : box17503_8_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1265_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1267_run (by decide +kernel)

def box17503_8_gram1265 : Tree 11 := .split 2 0xa2859183 1 8 (161374410411196) box17503_8_gram1266 box17503_8_gram1267
private theorem box17503_8_gram1265_checked : box17503_8_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1264_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1265_run box17503_8_gram1265_left_eq box17503_8_gram1265_right_eq box17503_8_gram1266_checked box17503_8_gram1267_checked

private def box17503_8_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1264_right.bind (run row17503Orientation.signs 6 0x75a8918354a151a887a384a1))).map Grid.toRows)
private def box17503_8_gram1268_run0 : Option (Grid 11) := box17503_8_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1268_run0_eq : (box17503_8_gram1264_right.bind (run row17503Orientation.signs 6 0x75a8918354a151a887a384a1)) = box17503_8_gram1268_run0 := by decide +kernel

private theorem box17503_8_gram1268_run : box17503_8_gram1264_right.bind (run row17503Orientation.signs 6 0x75a8918354a151a887a384a1) = box17503_8_gram1268_run0 :=
  box17503_8_gram1268_run0_eq

private def box17503_8_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1268_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1268_left : Option (Grid 11) := box17503_8_gram1268_leftRows.map Grid.ofRows
private theorem box17503_8_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1268_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1268_left := by decide +kernel

private def box17503_8_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1268_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1268_right : Option (Grid 11) := box17503_8_gram1268_rightRows.map Grid.ofRows
private theorem box17503_8_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1268_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1268_right := by decide +kernel

private def box17503_8_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1268_left.bind (run row17503Orientation.signs 8 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1a981a3814381a08140816571a9418031))).map Grid.toRows)
private def box17503_8_gram1269_run0 : Option (Grid 11) := box17503_8_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1269_run0_eq : (box17503_8_gram1268_left.bind (run row17503Orientation.signs 8 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1a981a3814381a08140816571a9418031)) = box17503_8_gram1269_run0 := by decide +kernel

private def box17503_8_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1269_run0.bind (run row17503Orientation.signs 8 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1))).map Grid.toRows)
private def box17503_8_gram1269_run8 : Option (Grid 11) := box17503_8_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1269_run8_eq : (box17503_8_gram1269_run0.bind (run row17503Orientation.signs 8 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1)) = box17503_8_gram1269_run8 := by decide +kernel

private def box17503_8_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1269_run8.bind (run row17503Orientation.signs 7 0x409890766054978387a190314031))).map Grid.toRows)
private def box17503_8_gram1269_run16 : Option (Grid 11) := box17503_8_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1269_run16_eq : (box17503_8_gram1269_run8.bind (run row17503Orientation.signs 7 0x409890766054978387a190314031)) = box17503_8_gram1269_run16 := by decide +kernel

private theorem box17503_8_gram1269_run : box17503_8_gram1268_left.bind (run row17503Orientation.signs 23 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1a981a3814381a08140816571a9418031) = box17503_8_gram1269_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1a981a3814381a08140816571a9418031 box17503_8_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1 box17503_8_gram1269_run8_eq (box17503_8_gram1269_run16_eq))

def box17503_8_gram1269 : Tree 11 := .close 23 0x409890766054978387a19031403184a054a093a870a850a8439887a384a1a981a3814381a08140816571a9418031
private theorem box17503_8_gram1269_checked : box17503_8_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1268_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1269_run (by decide +kernel)

private def box17503_8_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1268_right.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a89184918384a1a3814381a0814081657190318031))).map Grid.toRows)
private def box17503_8_gram1270_run0 : Option (Grid 11) := box17503_8_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1270_run0_eq : (box17503_8_gram1268_right.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a89184918384a1a3814381a0814081657190318031)) = box17503_8_gram1270_run0 := by decide +kernel

private def box17503_8_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1270_run0.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a891849183))).map Grid.toRows)
private def box17503_8_gram1270_run8 : Option (Grid 11) := box17503_8_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1270_run8_eq : (box17503_8_gram1270_run0.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a891849183)) = box17503_8_gram1270_run8 := by decide +kernel

private def box17503_8_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1270_run8.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251))).map Grid.toRows)
private def box17503_8_gram1270_run16 : Option (Grid 11) := box17503_8_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1270_run16_eq : (box17503_8_gram1270_run8.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a88694918432544251)) = box17503_8_gram1270_run16 := by decide +kernel

private def box17503_8_gram1270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1270_run16.bind (run row17503Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box17503_8_gram1270_run24 : Option (Grid 11) := box17503_8_gram1270_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1270_run24_eq : (box17503_8_gram1270_run16.bind (run row17503Orientation.signs 2 0x90629231)) = box17503_8_gram1270_run24 := by decide +kernel

private theorem box17503_8_gram1270_run : box17503_8_gram1268_right.bind (run row17503Orientation.signs 26 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a89184918384a1a3814381a0814081657190318031) = box17503_8_gram1270_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a89184918384a1a3814381a0814081657190318031 box17503_8_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a891849183 box17503_8_gram1270_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90629231213093a890a860a88694918432544251 box17503_8_gram1270_run16_eq (box17503_8_gram1270_run24_eq)))

def box17503_8_gram1270 : Tree 11 := .close 26 0x90629231213093a890a860a88694918432544251a94184a054a0645053a850a89184918384a1a3814381a0814081657190318031
private theorem box17503_8_gram1270_checked : box17503_8_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1268_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1270_run (by decide +kernel)

def box17503_8_gram1268 : Tree 11 := .split 6 0x75a8918354a151a887a384a1 1 8 (161374410411196) box17503_8_gram1269 box17503_8_gram1270
private theorem box17503_8_gram1268_checked : box17503_8_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1264_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1268_run box17503_8_gram1268_left_eq box17503_8_gram1268_right_eq box17503_8_gram1269_checked box17503_8_gram1270_checked

def box17503_8_gram1264 : Tree 11 := .split 5 0x938151a4918484a1a041 8 10 (-8743795089182) box17503_8_gram1265 box17503_8_gram1268
private theorem box17503_8_gram1264_checked : box17503_8_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1260_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1264_run box17503_8_gram1264_left_eq box17503_8_gram1264_right_eq box17503_8_gram1265_checked box17503_8_gram1268_checked

def box17503_8_gram1260 : Tree 11 := .split 2 0x43818031 1 10 (134972278045933) box17503_8_gram1261 box17503_8_gram1264
private theorem box17503_8_gram1260_checked : box17503_8_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1259_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1260_run box17503_8_gram1260_left_eq box17503_8_gram1260_right_eq box17503_8_gram1261_checked box17503_8_gram1264_checked

private def box17503_8_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1259_right.bind (run row17503Orientation.signs 8 0x438184a1903184a554a1938151a89183a0838031))).map Grid.toRows)
private def box17503_8_gram1271_run0 : Option (Grid 11) := box17503_8_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1271_run0_eq : (box17503_8_gram1259_right.bind (run row17503Orientation.signs 8 0x438184a1903184a554a1938151a89183a0838031)) = box17503_8_gram1271_run0 := by decide +kernel

private def box17503_8_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1271_run0.bind (run row17503Orientation.signs 2 0x438184a1))).map Grid.toRows)
private def box17503_8_gram1271_run8 : Option (Grid 11) := box17503_8_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1271_run8_eq : (box17503_8_gram1271_run0.bind (run row17503Orientation.signs 2 0x438184a1)) = box17503_8_gram1271_run8 := by decide +kernel

private theorem box17503_8_gram1271_run : box17503_8_gram1259_right.bind (run row17503Orientation.signs 10 0x438184a1903184a554a1938151a89183a0838031) = box17503_8_gram1271_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x438184a1903184a554a1938151a89183a0838031 box17503_8_gram1271_run0_eq (box17503_8_gram1271_run8_eq)

private def box17503_8_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1271_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1271_left : Option (Grid 11) := box17503_8_gram1271_leftRows.map Grid.ofRows
private theorem box17503_8_gram1271_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1271_run8 0 0 1 10 (134972278045933) false = box17503_8_gram1271_left := by decide +kernel

private def box17503_8_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1271_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1271_right : Option (Grid 11) := box17503_8_gram1271_rightRows.map Grid.ofRows
private theorem box17503_8_gram1271_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1271_run8 0 0 1 10 (134972278045933) true = box17503_8_gram1271_right := by decide +kernel

private def box17503_8_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1271_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a9419183938187a59184918375a184a1a381a371))).map Grid.toRows)
private def box17503_8_gram1272_run0 : Option (Grid 11) := box17503_8_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1272_run0_eq : (box17503_8_gram1271_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a9419183938187a59184918375a184a1a381a371)) = box17503_8_gram1272_run0 := by decide +kernel

private def box17503_8_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1272_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a89381a9419183))).map Grid.toRows)
private def box17503_8_gram1272_run8 : Option (Grid 11) := box17503_8_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1272_run8_eq : (box17503_8_gram1272_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a89381a9419183)) = box17503_8_gram1272_run8 := by decide +kernel

private theorem box17503_8_gram1272_run : box17503_8_gram1271_left.bind (run row17503Orientation.signs 15 0x93a8a941918393a89381a9419183938187a59184918375a184a1a381a371) = box17503_8_gram1272_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a941918393a89381a9419183938187a59184918375a184a1a381a371 box17503_8_gram1272_run0_eq (box17503_8_gram1272_run8_eq)

private def box17503_8_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1272_run8 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1272_left : Option (Grid 11) := box17503_8_gram1272_leftRows.map Grid.ofRows
private theorem box17503_8_gram1272_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1272_run8 0 0 8 10 (-8743795089182) false = box17503_8_gram1272_left := by decide +kernel

private def box17503_8_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1272_run8 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1272_right : Option (Grid 11) := box17503_8_gram1272_rightRows.map Grid.ofRows
private theorem box17503_8_gram1272_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1272_run8 0 0 8 10 (-8743795089182) true = box17503_8_gram1272_right := by decide +kernel

private def box17503_8_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1272_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a941a285918387a1))).map Grid.toRows)
private def box17503_8_gram1273_run0 : Option (Grid 11) := box17503_8_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1273_run0_eq : (box17503_8_gram1272_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a941a285918387a1)) = box17503_8_gram1273_run0 := by decide +kernel

private def box17503_8_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1273_run0.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_8_gram1273_run8 : Option (Grid 11) := box17503_8_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1273_run8_eq : (box17503_8_gram1273_run0.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8)) = box17503_8_gram1273_run8 := by decide +kernel

private theorem box17503_8_gram1273_run : box17503_8_gram1272_left.bind (run row17503Orientation.signs 14 0x93a891a89183a94193a891a89183a94193a891a8a941a285918387a1) = box17503_8_gram1273_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a891a89183a94193a891a89183a94193a891a8a941a285918387a1 box17503_8_gram1273_run0_eq (box17503_8_gram1273_run8_eq)

private def box17503_8_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1273_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1273_left : Option (Grid 11) := box17503_8_gram1273_leftRows.map Grid.ofRows
private theorem box17503_8_gram1273_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1273_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1273_left := by decide +kernel

private def box17503_8_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1273_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1273_right : Option (Grid 11) := box17503_8_gram1273_rightRows.map Grid.ofRows
private theorem box17503_8_gram1273_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1273_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1273_right := by decide +kernel

private def box17503_8_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1273_left.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a843989184918387a184a1a981a3814381a081a9418031))).map Grid.toRows)
private def box17503_8_gram1274_run0 : Option (Grid 11) := box17503_8_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1274_run0_eq : (box17503_8_gram1273_left.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a843989184918387a184a1a981a3814381a081a9418031)) = box17503_8_gram1274_run0 := by decide +kernel

private def box17503_8_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1274_run0.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a8439891849183))).map Grid.toRows)
private def box17503_8_gram1274_run8 : Option (Grid 11) := box17503_8_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1274_run8_eq : (box17503_8_gram1274_run0.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a8439891849183)) = box17503_8_gram1274_run8 := by decide +kernel

private def box17503_8_gram1274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1274_run8.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251))).map Grid.toRows)
private def box17503_8_gram1274_run16 : Option (Grid 11) := box17503_8_gram1274_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1274_run16_eq : (box17503_8_gram1274_run8.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251)) = box17503_8_gram1274_run16 := by decide +kernel

private def box17503_8_gram1274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1274_run16.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1))).map Grid.toRows)
private def box17503_8_gram1274_run24 : Option (Grid 11) := box17503_8_gram1274_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1274_run24_eq : (box17503_8_gram1274_run16.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a94197a891a890a87296918392a1)) = box17503_8_gram1274_run24 := by decide +kernel

private def box17503_8_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1274_run24.bind (run row17503Orientation.signs 5 0x84a08490a09840989076))).map Grid.toRows)
private def box17503_8_gram1274_run32 : Option (Grid 11) := box17503_8_gram1274_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1274_run32_eq : (box17503_8_gram1274_run24.bind (run row17503Orientation.signs 5 0x84a08490a09840989076)) = box17503_8_gram1274_run32 := by decide +kernel

private theorem box17503_8_gram1274_run : box17503_8_gram1273_left.bind (run row17503Orientation.signs 37 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a843989184918387a184a1a981a3814381a081a9418031) = box17503_8_gram1274_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a843989184918387a184a1a981a3814381a081a9418031 box17503_8_gram1274_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a8439891849183 box17503_8_gram1274_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251 box17503_8_gram1274_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x84a08490a098409890766072a94197a891a890a87296918392a1 box17503_8_gram1274_run24_eq (box17503_8_gram1274_run32_eq))))

def box17503_8_gram1274 : Tree 11 := .close 37 0x84a08490a098409890766072a94197a891a890a87296918392a1a981a94197a893a891a89183a981a251a941403193a851a870a843989184918387a184a1a981a3814381a081a9418031
private theorem box17503_8_gram1274_checked : box17503_8_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1273_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1274_run (by decide +kernel)

private def box17503_8_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1273_right.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a891848493918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1275_run0 : Option (Grid 11) := box17503_8_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run0_eq : (box17503_8_gram1273_right.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a891848493918384a1a3814381a0818031)) = box17503_8_gram1275_run0 := by decide +kernel

private def box17503_8_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1275_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a8))).map Grid.toRows)
private def box17503_8_gram1275_run8 : Option (Grid 11) := box17503_8_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run8_eq : (box17503_8_gram1275_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a8)) = box17503_8_gram1275_run8 := by decide +kernel

private def box17503_8_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1275_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a941))).map Grid.toRows)
private def box17503_8_gram1275_run16 : Option (Grid 11) := box17503_8_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run16_eq : (box17503_8_gram1275_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a941)) = box17503_8_gram1275_run16 := by decide +kernel

private def box17503_8_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1275_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a872969183))).map Grid.toRows)
private def box17503_8_gram1275_run24 : Option (Grid 11) := box17503_8_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run24_eq : (box17503_8_gram1275_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a872969183)) = box17503_8_gram1275_run24 := by decide +kernel

private def box17503_8_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1275_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a941))).map Grid.toRows)
private def box17503_8_gram1275_run32 : Option (Grid 11) := box17503_8_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run32_eq : (box17503_8_gram1275_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a941)) = box17503_8_gram1275_run32 := by decide +kernel

private def box17503_8_gram1275_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1275_run32.bind (run row17503Orientation.signs 6 0x905295a192a1a25121a0a290))).map Grid.toRows)
private def box17503_8_gram1275_run40 : Option (Grid 11) := box17503_8_gram1275_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1275_run40_eq : (box17503_8_gram1275_run32.bind (run row17503Orientation.signs 6 0x905295a192a1a25121a0a290)) = box17503_8_gram1275_run40 := by decide +kernel

private theorem box17503_8_gram1275_run : box17503_8_gram1273_right.bind (run row17503Orientation.signs 46 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a891848493918384a1a3814381a0818031) = box17503_8_gram1275_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a891848493918384a1a3814381a0818031 box17503_8_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a8 box17503_8_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a941 box17503_8_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a872969183 box17503_8_gram1275_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a941 box17503_8_gram1275_run32_eq (box17503_8_gram1275_run40_eq)))))

def box17503_8_gram1275 : Tree 11 := .close 46 0x905295a192a1a25121a0a290a98050a8a0985098906295a192a1a94191a890a891836072a94193a87296918392a1a391a94197a893a891a89183a94193a891a89183a251a94193a851a870a891848493918384a1a3814381a0818031
private theorem box17503_8_gram1275_checked : box17503_8_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1273_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1275_run (by decide +kernel)

def box17503_8_gram1273 : Tree 11 := .split 14 0x93a891a89183a94193a891a89183a94193a891a8a941a285918387a1 1 8 (185849149819938) box17503_8_gram1274 box17503_8_gram1275
private theorem box17503_8_gram1273_checked : box17503_8_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1272_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1273_run box17503_8_gram1273_left_eq box17503_8_gram1273_right_eq box17503_8_gram1274_checked box17503_8_gram1275_checked

private def box17503_8_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1272_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a84398a2859183708387a184a1a381a081))).map Grid.toRows)
private def box17503_8_gram1276_run0 : Option (Grid 11) := box17503_8_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run0_eq : (box17503_8_gram1272_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a84398a2859183708387a184a1a381a081)) = box17503_8_gram1276_run0 := by decide +kernel

private def box17503_8_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram1276_run8 : Option (Grid 11) := box17503_8_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run8_eq : (box17503_8_gram1276_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a8)) = box17503_8_gram1276_run8 := by decide +kernel

private def box17503_8_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1))).map Grid.toRows)
private def box17503_8_gram1276_run16 : Option (Grid 11) := box17503_8_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run16_eq : (box17503_8_gram1276_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1)) = box17503_8_gram1276_run16 := by decide +kernel

private def box17503_8_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254))).map Grid.toRows)
private def box17503_8_gram1276_run24 : Option (Grid 11) := box17503_8_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run24_eq : (box17503_8_gram1276_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254)) = box17503_8_gram1276_run24 := by decide +kernel

private def box17503_8_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1))).map Grid.toRows)
private def box17503_8_gram1276_run32 : Option (Grid 11) := box17503_8_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run32_eq : (box17503_8_gram1276_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1)) = box17503_8_gram1276_run32 := by decide +kernel

private def box17503_8_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a3919271))).map Grid.toRows)
private def box17503_8_gram1276_run40 : Option (Grid 11) := box17503_8_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run40_eq : (box17503_8_gram1276_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a3919271)) = box17503_8_gram1276_run40 := by decide +kernel

private def box17503_8_gram1276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a8))).map Grid.toRows)
private def box17503_8_gram1276_run48 : Option (Grid 11) := box17503_8_gram1276_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run48_eq : (box17503_8_gram1276_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a8)) = box17503_8_gram1276_run48 := by decide +kernel

private def box17503_8_gram1276_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run48.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072))).map Grid.toRows)
private def box17503_8_gram1276_run56 : Option (Grid 11) := box17503_8_gram1276_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run56_eq : (box17503_8_gram1276_run48.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072)) = box17503_8_gram1276_run56 := by decide +kernel

private def box17503_8_gram1276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run56.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a8))).map Grid.toRows)
private def box17503_8_gram1276_run64 : Option (Grid 11) := box17503_8_gram1276_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run64_eq : (box17503_8_gram1276_run56.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a8)) = box17503_8_gram1276_run64 := by decide +kernel

private def box17503_8_gram1276_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run64.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062))).map Grid.toRows)
private def box17503_8_gram1276_run72 : Option (Grid 11) := box17503_8_gram1276_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run72_eq : (box17503_8_gram1276_run64.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062)) = box17503_8_gram1276_run72 := by decide +kernel

private def box17503_8_gram1276_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run72.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a9802130))).map Grid.toRows)
private def box17503_8_gram1276_run80 : Option (Grid 11) := box17503_8_gram1276_run80Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run80_eq : (box17503_8_gram1276_run72.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a9802130)) = box17503_8_gram1276_run80 := by decide +kernel

private def box17503_8_gram1276_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run80.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183))).map Grid.toRows)
private def box17503_8_gram1276_run88 : Option (Grid 11) := box17503_8_gram1276_run88Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run88_eq : (box17503_8_gram1276_run80.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183)) = box17503_8_gram1276_run88 := by decide +kernel

private def box17503_8_gram1276_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run88.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980))).map Grid.toRows)
private def box17503_8_gram1276_run96 : Option (Grid 11) := box17503_8_gram1276_run96Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run96_eq : (box17503_8_gram1276_run88.bind (run row17503Orientation.signs 8 0x931093a890a891a49183a0839062a3919251a941a980)) = box17503_8_gram1276_run96 := by decide +kernel

private def box17503_8_gram1276_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1276_run96.bind (run row17503Orientation.signs 3 0x931093a890a8))).map Grid.toRows)
private def box17503_8_gram1276_run104 : Option (Grid 11) := box17503_8_gram1276_run104Rows.map Grid.ofRows
private theorem box17503_8_gram1276_run104_eq : (box17503_8_gram1276_run96.bind (run row17503Orientation.signs 3 0x931093a890a8)) = box17503_8_gram1276_run104 := by decide +kernel

private theorem box17503_8_gram1276_run : box17503_8_gram1272_right.bind (run row17503Orientation.signs 107 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a84398a2859183708387a184a1a381a081) = box17503_8_gram1276_run104 :=
  run_from_eq row17503Orientation.signs 8 99 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a84398a2859183708387a184a1a381a081 box17503_8_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 91 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a8 box17503_8_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 83 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1 box17503_8_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 75 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254 box17503_8_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 67 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1 box17503_8_gram1276_run32_eq (run_from_eq row17503Orientation.signs 8 59 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a3919271 box17503_8_gram1276_run40_eq (run_from_eq row17503Orientation.signs 8 51 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a8 box17503_8_gram1276_run48_eq (run_from_eq row17503Orientation.signs 8 43 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072 box17503_8_gram1276_run56_eq (run_from_eq row17503Orientation.signs 8 35 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a8 box17503_8_gram1276_run64_eq (run_from_eq row17503Orientation.signs 8 27 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062 box17503_8_gram1276_run72_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a9802130 box17503_8_gram1276_run80_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183 box17503_8_gram1276_run88_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a890a891a49183a0839062a3919251a941a980 box17503_8_gram1276_run96_eq (box17503_8_gram1276_run104_eq)))))))))))))

def box17503_8_gram1276 : Tree 11 := .close 107 0x931093a890a891a49183a0839062a3919251a941a980a380213095a893a8a09891a432549183906295a1a39192714251a941a980213093a853a891a872963254605491839062a391657192714251a9412130612097a893a853a891a872963254605491836072a391657192714251a9412130612097a893a891a87296619432549183a39192714251a94197a893a891a87296918392a1a251a9416450213097a893a891a83254918365714251a94193a891a8918354a1a941403175a893a853a891a851a850a84398a2859183708387a184a1a381a081
private theorem box17503_8_gram1276_checked : box17503_8_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1272_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1276_run (by decide +kernel)

def box17503_8_gram1272 : Tree 11 := .split 15 0x93a8a941918393a89381a9419183938187a59184918375a184a1a381a371 8 10 (-8743795089182) box17503_8_gram1273 box17503_8_gram1276
private theorem box17503_8_gram1272_checked : box17503_8_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1271_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1272_run box17503_8_gram1272_left_eq box17503_8_gram1272_right_eq box17503_8_gram1273_checked box17503_8_gram1276_checked

private def box17503_8_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1271_right.bind (run row17503Orientation.signs 6 0x938151a49184918384a1a371))).map Grid.toRows)
private def box17503_8_gram1277_run0 : Option (Grid 11) := box17503_8_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1277_run0_eq : (box17503_8_gram1271_right.bind (run row17503Orientation.signs 6 0x938151a49184918384a1a371)) = box17503_8_gram1277_run0 := by decide +kernel

private theorem box17503_8_gram1277_run : box17503_8_gram1271_right.bind (run row17503Orientation.signs 6 0x938151a49184918384a1a371) = box17503_8_gram1277_run0 :=
  box17503_8_gram1277_run0_eq

private def box17503_8_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1277_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1277_left : Option (Grid 11) := box17503_8_gram1277_leftRows.map Grid.ofRows
private theorem box17503_8_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1277_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1277_left := by decide +kernel

private def box17503_8_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1277_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1277_right : Option (Grid 11) := box17503_8_gram1277_rightRows.map Grid.ofRows
private theorem box17503_8_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1277_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1277_right := by decide +kernel

private def box17503_8_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1277_left.bind (run row17503Orientation.signs 8 0x93a8a94191a8a941918393a8a941918393a8a94195a8a2859183a381))).map Grid.toRows)
private def box17503_8_gram1278_run0 : Option (Grid 11) := box17503_8_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1278_run0_eq : (box17503_8_gram1277_left.bind (run row17503Orientation.signs 8 0x93a8a94191a8a941918393a8a941918393a8a94195a8a2859183a381)) = box17503_8_gram1278_run0 := by decide +kernel

private def box17503_8_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1278_run0.bind (run row17503Orientation.signs 6 0x93a8a94191a8a941918393a8))).map Grid.toRows)
private def box17503_8_gram1278_run8 : Option (Grid 11) := box17503_8_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1278_run8_eq : (box17503_8_gram1278_run0.bind (run row17503Orientation.signs 6 0x93a8a94191a8a941918393a8)) = box17503_8_gram1278_run8 := by decide +kernel

private theorem box17503_8_gram1278_run : box17503_8_gram1277_left.bind (run row17503Orientation.signs 14 0x93a8a94191a8a941918393a8a941918393a8a94195a8a2859183a381) = box17503_8_gram1278_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a94191a8a941918393a8a941918393a8a94195a8a2859183a381 box17503_8_gram1278_run0_eq (box17503_8_gram1278_run8_eq)

private def box17503_8_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1278_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1278_left : Option (Grid 11) := box17503_8_gram1278_leftRows.map Grid.ofRows
private theorem box17503_8_gram1278_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1278_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1278_left := by decide +kernel

private def box17503_8_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1278_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1278_right : Option (Grid 11) := box17503_8_gram1278_rightRows.map Grid.ofRows
private theorem box17503_8_gram1278_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1278_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1278_right := by decide +kernel

private def box17503_8_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1278_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94191a893a851a887a3a38143818031))).map Grid.toRows)
private def box17503_8_gram1279_run0 : Option (Grid 11) := box17503_8_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1279_run0_eq : (box17503_8_gram1278_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94191a893a851a887a3a38143818031)) = box17503_8_gram1279_run0 := by decide +kernel

private def box17503_8_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183))).map Grid.toRows)
private def box17503_8_gram1279_run8 : Option (Grid 11) := box17503_8_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1279_run8_eq : (box17503_8_gram1279_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183)) = box17503_8_gram1279_run8 := by decide +kernel

private def box17503_8_gram1279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_8_gram1279_run16 : Option (Grid 11) := box17503_8_gram1279_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1279_run16_eq : (box17503_8_gram1279_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_8_gram1279_run16 := by decide +kernel

private def box17503_8_gram1279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_8_gram1279_run24 : Option (Grid 11) := box17503_8_gram1279_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1279_run24_eq : (box17503_8_gram1279_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8)) = box17503_8_gram1279_run24 := by decide +kernel

private def box17503_8_gram1279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_8_gram1279_run32 : Option (Grid 11) := box17503_8_gram1279_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1279_run32_eq : (box17503_8_gram1279_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_8_gram1279_run32 := by decide +kernel

private theorem box17503_8_gram1279_run : box17503_8_gram1278_left.bind (run row17503Orientation.signs 33 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94191a893a851a887a3a38143818031) = box17503_8_gram1279_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94191a893a851a887a3a38143818031 box17503_8_gram1279_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183 box17503_8_gram1279_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_8_gram1279_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a89183a94193a891a89183a94193a8 box17503_8_gram1279_run24_eq (box17503_8_gram1279_run32_eq))))

private def box17503_8_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1279_run32 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1279_left : Option (Grid 11) := box17503_8_gram1279_leftRows.map Grid.ofRows
private theorem box17503_8_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1279_run32 0 0 1 10 (141283702193771) false = box17503_8_gram1279_left := by decide +kernel

private def box17503_8_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1279_run32 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1279_right : Option (Grid 11) := box17503_8_gram1279_rightRows.map Grid.ofRows
private theorem box17503_8_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1279_run32 0 0 1 10 (141283702193771) true = box17503_8_gram1279_right := by decide +kernel

private def box17503_8_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_left.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a184a154a192a1a981a381a081a251a941))).map Grid.toRows)
private def box17503_8_gram1280_run0 : Option (Grid 11) := box17503_8_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1280_run0_eq : (box17503_8_gram1279_left.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a184a154a192a1a981a381a081a251a941)) = box17503_8_gram1280_run0 := by decide +kernel

private def box17503_8_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1280_run0.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a1))).map Grid.toRows)
private def box17503_8_gram1280_run8 : Option (Grid 11) := box17503_8_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1280_run8_eq : (box17503_8_gram1280_run0.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a1)) = box17503_8_gram1280_run8 := by decide +kernel

private def box17503_8_gram1280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1280_run8.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a8))).map Grid.toRows)
private def box17503_8_gram1280_run16 : Option (Grid 11) := box17503_8_gram1280_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1280_run16_eq : (box17503_8_gram1280_run8.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a8)) = box17503_8_gram1280_run16 := by decide +kernel

private def box17503_8_gram1280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1280_run16.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a8907632548493))).map Grid.toRows)
private def box17503_8_gram1280_run24 : Option (Grid 11) := box17503_8_gram1280_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1280_run24_eq : (box17503_8_gram1280_run16.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941a290213093a891a890a8907632548493)) = box17503_8_gram1280_run24 := by decide +kernel

private def box17503_8_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1280_run24.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941))).map Grid.toRows)
private def box17503_8_gram1280_run32 : Option (Grid 11) := box17503_8_gram1280_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1280_run32_eq : (box17503_8_gram1280_run24.bind (run row17503Orientation.signs 8 0x809484934093906292a14381a251a941)) = box17503_8_gram1280_run32 := by decide +kernel

private theorem box17503_8_gram1280_run : box17503_8_gram1279_left.bind (run row17503Orientation.signs 40 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a184a154a192a1a981a381a081a251a941) = box17503_8_gram1280_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a184a154a192a1a981a381a081a251a941 box17503_8_gram1280_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a1 box17503_8_gram1280_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a8 box17503_8_gram1280_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809484934093906292a14381a251a941a290213093a891a890a8907632548493 box17503_8_gram1280_run24_eq (box17503_8_gram1280_run32_eq))))

def box17503_8_gram1280 : Tree 11 := .close 40 0x809484934093906292a14381a251a941a290213093a891a890a890763254849391836072a3914251a941403197a893a853a891a851a870a843987296978387a184a154a192a1a981a381a081a251a941
private theorem box17503_8_gram1280_checked : box17503_8_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1279_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1280_run (by decide +kernel)

private def box17503_8_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1279_right.bind (run row17503Orientation.signs 8 0x906292856072954182a090a870a8729654a192a1a25197a891a851a487a3a381a081a941))).map Grid.toRows)
private def box17503_8_gram1281_run0 : Option (Grid 11) := box17503_8_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1281_run0_eq : (box17503_8_gram1279_right.bind (run row17503Orientation.signs 8 0x906292856072954182a090a870a8729654a192a1a25197a891a851a487a3a381a081a941)) = box17503_8_gram1281_run0 := by decide +kernel

private def box17503_8_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1281_run0.bind (run row17503Orientation.signs 8 0x906292856072954182a090a870a8729654a192a1))).map Grid.toRows)
private def box17503_8_gram1281_run8 : Option (Grid 11) := box17503_8_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1281_run8_eq : (box17503_8_gram1281_run0.bind (run row17503Orientation.signs 8 0x906292856072954182a090a870a8729654a192a1)) = box17503_8_gram1281_run8 := by decide +kernel

private def box17503_8_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1281_run8.bind (run row17503Orientation.signs 2 0x90629285))).map Grid.toRows)
private def box17503_8_gram1281_run16 : Option (Grid 11) := box17503_8_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1281_run16_eq : (box17503_8_gram1281_run8.bind (run row17503Orientation.signs 2 0x90629285)) = box17503_8_gram1281_run16 := by decide +kernel

private theorem box17503_8_gram1281_run : box17503_8_gram1279_right.bind (run row17503Orientation.signs 18 0x906292856072954182a090a870a8729654a192a1a25197a891a851a487a3a381a081a941) = box17503_8_gram1281_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x906292856072954182a090a870a8729654a192a1a25197a891a851a487a3a381a081a941 box17503_8_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x906292856072954182a090a870a8729654a192a1 box17503_8_gram1281_run8_eq (box17503_8_gram1281_run16_eq))

def box17503_8_gram1281 : Tree 11 := .close 18 0x906292856072954182a090a870a8729654a192a1a25197a891a851a487a3a381a081a941
private theorem box17503_8_gram1281_checked : box17503_8_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1279_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1281_run (by decide +kernel)

def box17503_8_gram1279 : Tree 11 := .split 33 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94191a893a851a887a3a38143818031 1 10 (141283702193771) box17503_8_gram1280 box17503_8_gram1281
private theorem box17503_8_gram1279_checked : box17503_8_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1278_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1279_run box17503_8_gram1279_left_eq box17503_8_gram1279_right_eq box17503_8_gram1280_checked box17503_8_gram1281_checked

private def box17503_8_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1278_right.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a8439891848493918384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1282_run0 : Option (Grid 11) := box17503_8_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run0_eq : (box17503_8_gram1278_right.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a8439891848493918384a1a3814381a08150818031)) = box17503_8_gram1282_run0 := by decide +kernel

private def box17503_8_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a843989184))).map Grid.toRows)
private def box17503_8_gram1282_run8 : Option (Grid 11) := box17503_8_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run8_eq : (box17503_8_gram1282_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a843989184)) = box17503_8_gram1282_run8 := by decide +kernel

private def box17503_8_gram1282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run8.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a89183))).map Grid.toRows)
private def box17503_8_gram1282_run16 : Option (Grid 11) := box17503_8_gram1282_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run16_eq : (box17503_8_gram1282_run8.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a89183)) = box17503_8_gram1282_run16 := by decide +kernel

private def box17503_8_gram1282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run16.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a892858493))).map Grid.toRows)
private def box17503_8_gram1282_run24 : Option (Grid 11) := box17503_8_gram1282_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run24_eq : (box17503_8_gram1282_run16.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a892858493)) = box17503_8_gram1282_run24 := by decide +kernel

private def box17503_8_gram1282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run24.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8))).map Grid.toRows)
private def box17503_8_gram1282_run32 : Option (Grid 11) := box17503_8_gram1282_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run32_eq : (box17503_8_gram1282_run24.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8)) = box17503_8_gram1282_run32 := by decide +kernel

private def box17503_8_gram1282_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run32.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a0988493))).map Grid.toRows)
private def box17503_8_gram1282_run40 : Option (Grid 11) := box17503_8_gram1282_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run40_eq : (box17503_8_gram1282_run32.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a0988493)) = box17503_8_gram1282_run40 := by decide +kernel

private def box17503_8_gram1282_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run40.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381))).map Grid.toRows)
private def box17503_8_gram1282_run48 : Option (Grid 11) := box17503_8_gram1282_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run48_eq : (box17503_8_gram1282_run40.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381)) = box17503_8_gram1282_run48 := by decide +kernel

private def box17503_8_gram1282_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run48.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a8))).map Grid.toRows)
private def box17503_8_gram1282_run56 : Option (Grid 11) := box17503_8_gram1282_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run56_eq : (box17503_8_gram1282_run48.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a8)) = box17503_8_gram1282_run56 := by decide +kernel

private def box17503_8_gram1282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1282_run56.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251))).map Grid.toRows)
private def box17503_8_gram1282_run64 : Option (Grid 11) := box17503_8_gram1282_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1282_run64_eq : (box17503_8_gram1282_run56.bind (run row17503Orientation.signs 8 0x809484934093905292a140a14381a251)) = box17503_8_gram1282_run64 := by decide +kernel

private theorem box17503_8_gram1282_run : box17503_8_gram1278_right.bind (run row17503Orientation.signs 72 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a8439891848493918384a1a3814381a08150818031) = box17503_8_gram1282_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a8439891848493918384a1a3814381a08150818031 box17503_8_gram1282_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a843989184 box17503_8_gram1282_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a89183 box17503_8_gram1282_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a892858493 box17503_8_gram1282_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8 box17503_8_gram1282_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a0988493 box17503_8_gram1282_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381 box17503_8_gram1282_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a8 box17503_8_gram1282_run56_eq (box17503_8_gram1282_run64_eq))))))))

def box17503_8_gram1282 : Tree 11 := .close 72 0x809484934093905292a140a14381a251a9419541a290a9809180215093a891a890a850a8a098928584939052a3914381a941954182a093a891a850a8a098849391839052a3914381a941954193a891a8849391834381a94193a891a89285849391834381a941954182a093a891a8918354a1a251a94193a851a850a8439891848493918384a1a3814381a08150818031
private theorem box17503_8_gram1282_checked : box17503_8_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1278_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1282_run (by decide +kernel)

def box17503_8_gram1278 : Tree 11 := .split 14 0x93a8a94191a8a941918393a8a941918393a8a94195a8a2859183a381 1 8 (185849149819938) box17503_8_gram1279 box17503_8_gram1282
private theorem box17503_8_gram1278_checked : box17503_8_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1277_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1278_run box17503_8_gram1278_left_eq box17503_8_gram1278_right_eq box17503_8_gram1279_checked box17503_8_gram1282_checked

private def box17503_8_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1277_right.bind (run row17503Orientation.signs 8 0x82a5918393a891a8a941918393a854a1a251a94195a851a8918484a1))).map Grid.toRows)
private def box17503_8_gram1283_run0 : Option (Grid 11) := box17503_8_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1283_run0_eq : (box17503_8_gram1277_right.bind (run row17503Orientation.signs 8 0x82a5918393a891a8a941918393a854a1a251a94195a851a8918484a1)) = box17503_8_gram1283_run0 := by decide +kernel

private def box17503_8_gram1283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1283_run0.bind (run row17503Orientation.signs 6 0x82a5918393a891a8a9419183))).map Grid.toRows)
private def box17503_8_gram1283_run8 : Option (Grid 11) := box17503_8_gram1283_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1283_run8_eq : (box17503_8_gram1283_run0.bind (run row17503Orientation.signs 6 0x82a5918393a891a8a9419183)) = box17503_8_gram1283_run8 := by decide +kernel

private theorem box17503_8_gram1283_run : box17503_8_gram1277_right.bind (run row17503Orientation.signs 14 0x82a5918393a891a8a941918393a854a1a251a94195a851a8918484a1) = box17503_8_gram1283_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a5918393a891a8a941918393a854a1a251a94195a851a8918484a1 box17503_8_gram1283_run0_eq (box17503_8_gram1283_run8_eq)

private def box17503_8_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1283_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1283_left : Option (Grid 11) := box17503_8_gram1283_leftRows.map Grid.ofRows
private theorem box17503_8_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1283_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1283_left := by decide +kernel

private def box17503_8_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1283_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1283_right : Option (Grid 11) := box17503_8_gram1283_rightRows.map Grid.ofRows
private theorem box17503_8_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1283_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1283_right := by decide +kernel

private def box17503_8_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1283_left.bind (run row17503Orientation.signs 8 0x9062925160546571403175a891a890a850a84398928584a14381a08195418031))).map Grid.toRows)
private def box17503_8_gram1284_run0 : Option (Grid 11) := box17503_8_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1284_run0_eq : (box17503_8_gram1283_left.bind (run row17503Orientation.signs 8 0x9062925160546571403175a891a890a850a84398928584a14381a08195418031)) = box17503_8_gram1284_run0 := by decide +kernel

private def box17503_8_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1284_run0.bind (run row17503Orientation.signs 8 0x9062925160546571403175a891a890a8))).map Grid.toRows)
private def box17503_8_gram1284_run8 : Option (Grid 11) := box17503_8_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1284_run8_eq : (box17503_8_gram1284_run0.bind (run row17503Orientation.signs 8 0x9062925160546571403175a891a890a8)) = box17503_8_gram1284_run8 := by decide +kernel

private theorem box17503_8_gram1284_run : box17503_8_gram1283_left.bind (run row17503Orientation.signs 16 0x9062925160546571403175a891a890a850a84398928584a14381a08195418031) = box17503_8_gram1284_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9062925160546571403175a891a890a850a84398928584a14381a08195418031 box17503_8_gram1284_run0_eq (box17503_8_gram1284_run8_eq)

def box17503_8_gram1284 : Tree 11 := .close 16 0x9062925160546571403175a891a890a850a84398928584a14381a08195418031
private theorem box17503_8_gram1284_checked : box17503_8_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1283_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1284_run (by decide +kernel)

private def box17503_8_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1283_right.bind (run row17503Orientation.signs 8 0x4098849390524381925195414031215093a891a851a850a8439892858493918384a1a3814381a0815081a94195418031))).map Grid.toRows)
private def box17503_8_gram1285_run0 : Option (Grid 11) := box17503_8_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1285_run0_eq : (box17503_8_gram1283_right.bind (run row17503Orientation.signs 8 0x4098849390524381925195414031215093a891a851a850a8439892858493918384a1a3814381a0815081a94195418031)) = box17503_8_gram1285_run0 := by decide +kernel

private def box17503_8_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1285_run0.bind (run row17503Orientation.signs 8 0x4098849390524381925195414031215093a891a851a850a84398928584939183))).map Grid.toRows)
private def box17503_8_gram1285_run8 : Option (Grid 11) := box17503_8_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1285_run8_eq : (box17503_8_gram1285_run0.bind (run row17503Orientation.signs 8 0x4098849390524381925195414031215093a891a851a850a84398928584939183)) = box17503_8_gram1285_run8 := by decide +kernel

private def box17503_8_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1285_run8.bind (run row17503Orientation.signs 8 0x40988493905243819251954140312150))).map Grid.toRows)
private def box17503_8_gram1285_run16 : Option (Grid 11) := box17503_8_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1285_run16_eq : (box17503_8_gram1285_run8.bind (run row17503Orientation.signs 8 0x40988493905243819251954140312150)) = box17503_8_gram1285_run16 := by decide +kernel

private theorem box17503_8_gram1285_run : box17503_8_gram1283_right.bind (run row17503Orientation.signs 24 0x4098849390524381925195414031215093a891a851a850a8439892858493918384a1a3814381a0815081a94195418031) = box17503_8_gram1285_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098849390524381925195414031215093a891a851a850a8439892858493918384a1a3814381a0815081a94195418031 box17503_8_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098849390524381925195414031215093a891a851a850a84398928584939183 box17503_8_gram1285_run8_eq (box17503_8_gram1285_run16_eq))

def box17503_8_gram1285 : Tree 11 := .close 24 0x4098849390524381925195414031215093a891a851a850a8439892858493918384a1a3814381a0815081a94195418031
private theorem box17503_8_gram1285_checked : box17503_8_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1283_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1285_run (by decide +kernel)

def box17503_8_gram1283 : Tree 11 := .split 14 0x82a5918393a891a8a941918393a854a1a251a94195a851a8918484a1 1 8 (185849149819938) box17503_8_gram1284 box17503_8_gram1285
private theorem box17503_8_gram1283_checked : box17503_8_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1277_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1283_run box17503_8_gram1283_left_eq box17503_8_gram1283_right_eq box17503_8_gram1284_checked box17503_8_gram1285_checked

def box17503_8_gram1277 : Tree 11 := .split 6 0x938151a49184918384a1a371 8 10 (-8743795089182) box17503_8_gram1278 box17503_8_gram1283
private theorem box17503_8_gram1277_checked : box17503_8_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1271_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1277_run box17503_8_gram1277_left_eq box17503_8_gram1277_right_eq box17503_8_gram1278_checked box17503_8_gram1283_checked

def box17503_8_gram1271 : Tree 11 := .split 10 0x438184a1903184a554a1938151a89183a0838031 1 10 (134972278045933) box17503_8_gram1272 box17503_8_gram1277
private theorem box17503_8_gram1271_checked : box17503_8_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1259_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1271_run box17503_8_gram1271_left_eq box17503_8_gram1271_right_eq box17503_8_gram1272_checked box17503_8_gram1277_checked

def box17503_8_gram1259 : Tree 11 := .split 1 0xa083 1 8 (173611780115567) box17503_8_gram1260 box17503_8_gram1271
theorem box17503_8_gram1259_checked : box17503_8_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1259_run box17503_8_gram1259_left_eq box17503_8_gram1259_right_eq box17503_8_gram1260_checked box17503_8_gram1271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

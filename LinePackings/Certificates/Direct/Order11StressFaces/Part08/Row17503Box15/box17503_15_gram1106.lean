module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1106_run : box17503_15_gram1066_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1066_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1066_right

private def box17503_15_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1066_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1106_left : Option (Grid 11) := box17503_15_gram1106_leftRows.map Grid.ofRows
private theorem box17503_15_gram1106_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1066_right 0 0 1 8 (129488755795221) false = box17503_15_gram1106_left := by decide +kernel

private def box17503_15_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1066_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1106_right : Option (Grid 11) := box17503_15_gram1106_rightRows.map Grid.ofRows
private theorem box17503_15_gram1106_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1066_right 0 0 1 8 (129488755795221) true = box17503_15_gram1106_right := by decide +kernel

private def box17503_15_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1106_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_15_gram1107_run0 : Option (Grid 11) := box17503_15_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1107_run0_eq : (box17503_15_gram1106_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_15_gram1107_run0 := by decide +kernel

private theorem box17503_15_gram1107_run : box17503_15_gram1106_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_15_gram1107_run0 :=
  box17503_15_gram1107_run0_eq

private def box17503_15_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1107_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1107_left : Option (Grid 11) := box17503_15_gram1107_leftRows.map Grid.ofRows
private theorem box17503_15_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1107_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1107_left := by decide +kernel

private def box17503_15_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1107_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1107_right : Option (Grid 11) := box17503_15_gram1107_rightRows.map Grid.ofRows
private theorem box17503_15_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1107_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1107_right := by decide +kernel

private def box17503_15_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1107_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram1108_run0 : Option (Grid 11) := box17503_15_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1108_run0_eq : (box17503_15_gram1107_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram1108_run0 := by decide +kernel

private theorem box17503_15_gram1108_run : box17503_15_gram1107_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram1108_run0 :=
  box17503_15_gram1108_run0_eq

private def box17503_15_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1108_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1108_left : Option (Grid 11) := box17503_15_gram1108_leftRows.map Grid.ofRows
private theorem box17503_15_gram1108_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1108_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1108_left := by decide +kernel

private def box17503_15_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1108_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1108_right : Option (Grid 11) := box17503_15_gram1108_rightRows.map Grid.ofRows
private theorem box17503_15_gram1108_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1108_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1108_right := by decide +kernel

private def box17503_15_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1108_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a5718387a14081a25184a051a887a3a381a081))).map Grid.toRows)
private def box17503_15_gram1109_run0 : Option (Grid 11) := box17503_15_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1109_run0_eq : (box17503_15_gram1108_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a5718387a14081a25184a051a887a3a381a081)) = box17503_15_gram1109_run0 := by decide +kernel

private def box17503_15_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1109_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a57183))).map Grid.toRows)
private def box17503_15_gram1109_run8 : Option (Grid 11) := box17503_15_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1109_run8_eq : (box17503_15_gram1109_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a57183)) = box17503_15_gram1109_run8 := by decide +kernel

private def box17503_15_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1109_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a2859781))).map Grid.toRows)
private def box17503_15_gram1109_run16 : Option (Grid 11) := box17503_15_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1109_run16_eq : (box17503_15_gram1109_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a021a0a2859781)) = box17503_15_gram1109_run16 := by decide +kernel

private def box17503_15_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1109_run16.bind (run row17503Orientation.signs 2 0x42989276))).map Grid.toRows)
private def box17503_15_gram1109_run24 : Option (Grid 11) := box17503_15_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1109_run24_eq : (box17503_15_gram1109_run16.bind (run row17503Orientation.signs 2 0x42989276)) = box17503_15_gram1109_run24 := by decide +kernel

private theorem box17503_15_gram1109_run : box17503_15_gram1108_left.bind (run row17503Orientation.signs 26 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a5718387a14081a25184a051a887a3a381a081) = box17503_15_gram1109_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a5718387a14081a25184a051a887a3a381a081 box17503_15_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a57183 box17503_15_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4298927692a172a142a182a042a021a0a2859781 box17503_15_gram1109_run16_eq (box17503_15_gram1109_run24_eq)))

def box17503_15_gram1109 : Tree 11 := .close 26 0x4298927692a172a142a182a042a021a0a285978182a0a980a285918484a082a082a5718387a14081a25184a051a887a3a381a081
private theorem box17503_15_gram1109_checked : box17503_15_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1108_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1109_run (by decide +kernel)

private def box17503_15_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1108_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a25184a075a851a887a384a1a381a0814081))).map Grid.toRows)
private def box17503_15_gram1110_run0 : Option (Grid 11) := box17503_15_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1110_run0_eq : (box17503_15_gram1108_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a25184a075a851a887a384a1a381a0814081)) = box17503_15_gram1110_run0 := by decide +kernel

private def box17503_15_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1110_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a251))).map Grid.toRows)
private def box17503_15_gram1110_run8 : Option (Grid 11) := box17503_15_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1110_run8_eq : (box17503_15_gram1110_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a251)) = box17503_15_gram1110_run8 := by decide +kernel

private def box17503_15_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1110_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1))).map Grid.toRows)
private def box17503_15_gram1110_run16 : Option (Grid 11) := box17503_15_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1110_run16_eq : (box17503_15_gram1110_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a182a02130321021a99276a285728575a1)) = box17503_15_gram1110_run16 := by decide +kernel

private def box17503_15_gram1110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1110_run16.bind (run row17503Orientation.signs 7 0x219821a772969276a285728592a1))).map Grid.toRows)
private def box17503_15_gram1110_run24 : Option (Grid 11) := box17503_15_gram1110_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1110_run24_eq : (box17503_15_gram1110_run16.bind (run row17503Orientation.signs 7 0x219821a772969276a285728592a1)) = box17503_15_gram1110_run24 := by decide +kernel

private theorem box17503_15_gram1110_run : box17503_15_gram1108_right.bind (run row17503Orientation.signs 31 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a25184a075a851a887a384a1a381a0814081) = box17503_15_gram1110_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a25184a075a851a887a384a1a381a0814081 box17503_15_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a251 box17503_15_gram1110_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x219821a772969276a285728592a182a02130321021a99276a285728575a1 box17503_15_gram1110_run16_eq (box17503_15_gram1110_run24_eq)))

def box17503_15_gram1110 : Tree 11 := .close 31 0x219821a772969276a285728592a182a02130321021a99276a285728575a1a9819781873182a09184718387a1a25184a075a851a887a384a1a381a0814081
private theorem box17503_15_gram1110_checked : box17503_15_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1108_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1110_run (by decide +kernel)

def box17503_15_gram1108 : Tree 11 := .split 1 0x84a1 8 10 (-115145091884018) box17503_15_gram1109 box17503_15_gram1110
private theorem box17503_15_gram1108_checked : box17503_15_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1107_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1108_run box17503_15_gram1108_left_eq box17503_15_gram1108_right_eq box17503_15_gram1109_checked box17503_15_gram1110_checked

private def box17503_15_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1107_right.bind (run row17503Orientation.signs 3 0x91a451a484a1))).map Grid.toRows)
private def box17503_15_gram1111_run0 : Option (Grid 11) := box17503_15_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1111_run0_eq : (box17503_15_gram1107_right.bind (run row17503Orientation.signs 3 0x91a451a484a1)) = box17503_15_gram1111_run0 := by decide +kernel

private theorem box17503_15_gram1111_run : box17503_15_gram1107_right.bind (run row17503Orientation.signs 3 0x91a451a484a1) = box17503_15_gram1111_run0 :=
  box17503_15_gram1111_run0_eq

private def box17503_15_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1111_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1111_left : Option (Grid 11) := box17503_15_gram1111_leftRows.map Grid.ofRows
private theorem box17503_15_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1111_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1111_left := by decide +kernel

private def box17503_15_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1111_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1111_right : Option (Grid 11) := box17503_15_gram1111_rightRows.map Grid.ofRows
private theorem box17503_15_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1111_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1111_right := by decide +kernel

private def box17503_15_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1111_left.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a082a554a14081a25151a850a8a381a081))).map Grid.toRows)
private def box17503_15_gram1112_run0 : Option (Grid 11) := box17503_15_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run0_eq : (box17503_15_gram1111_left.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a082a554a14081a25151a850a8a381a081)) = box17503_15_gram1112_run0 := by decide +kernel

private def box17503_15_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1112_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1112_run8 : Option (Grid 11) := box17503_15_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run8_eq : (box17503_15_gram1112_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a0)) = box17503_15_gram1112_run8 := by decide +kernel

private def box17503_15_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1112_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0))).map Grid.toRows)
private def box17503_15_gram1112_run16 : Option (Grid 11) := box17503_15_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run16_eq : (box17503_15_gram1112_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0)) = box17503_15_gram1112_run16 := by decide +kernel

private def box17503_15_gram1112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1112_run16.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a2))).map Grid.toRows)
private def box17503_15_gram1112_run24 : Option (Grid 11) := box17503_15_gram1112_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run24_eq : (box17503_15_gram1112_run16.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a2)) = box17503_15_gram1112_run24 := by decide +kernel

private def box17503_15_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1112_run24.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081))).map Grid.toRows)
private def box17503_15_gram1112_run32 : Option (Grid 11) := box17503_15_gram1112_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run32_eq : (box17503_15_gram1112_run24.bind (run row17503Orientation.signs 8 0x908490a28490a940409890a2905292a19081)) = box17503_15_gram1112_run32 := by decide +kernel

private def box17503_15_gram1112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1112_run32.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_15_gram1112_run40 : Option (Grid 11) := box17503_15_gram1112_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1112_run40_eq : (box17503_15_gram1112_run32.bind (run row17503Orientation.signs 1 0x9084)) = box17503_15_gram1112_run40 := by decide +kernel

private theorem box17503_15_gram1112_run : box17503_15_gram1111_left.bind (run row17503Orientation.signs 41 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a082a554a14081a25151a850a8a381a081) = box17503_15_gram1112_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a082a554a14081a25151a850a8a381a081 box17503_15_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a0 box17503_15_gram1112_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0 box17503_15_gram1112_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a2 box17503_15_gram1112_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a28490a940409890a2905292a19081 box17503_15_gram1112_run32_eq (box17503_15_gram1112_run40_eq)))))

def box17503_15_gram1112 : Tree 11 := .close 41 0x908490a28490a940409890a2905292a19081a941954391a290a19381a94153a891a250a292a1a32121a0a9803280a28582a0a28543814081904184a082a0a28582a082a554a14081a25151a850a8a381a081
private theorem box17503_15_gram1112_checked : box17503_15_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1111_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1112_run (by decide +kernel)

private def box17503_15_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1111_right.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0a251904151a850a8918484a1a0814081))).map Grid.toRows)
private def box17503_15_gram1113_run0 : Option (Grid 11) := box17503_15_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1113_run0_eq : (box17503_15_gram1111_right.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0a251904151a850a8918484a1a0814081)) = box17503_15_gram1113_run0 := by decide +kernel

private def box17503_15_gram1113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1113_run0.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1113_run8 : Option (Grid 11) := box17503_15_gram1113_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1113_run8_eq : (box17503_15_gram1113_run0.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0)) = box17503_15_gram1113_run8 := by decide +kernel

private def box17503_15_gram1113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1113_run8.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a0))).map Grid.toRows)
private def box17503_15_gram1113_run16 : Option (Grid 11) := box17503_15_gram1113_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1113_run16_eq : (box17503_15_gram1113_run8.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a0)) = box17503_15_gram1113_run16 := by decide +kernel

private def box17503_15_gram1113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1113_run16.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285))).map Grid.toRows)
private def box17503_15_gram1113_run24 : Option (Grid 11) := box17503_15_gram1113_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1113_run24_eq : (box17503_15_gram1113_run16.bind (run row17503Orientation.signs 8 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285)) = box17503_15_gram1113_run24 := by decide +kernel

private def box17503_15_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1113_run24.bind (run row17503Orientation.signs 5 0xa092a04192a0a980a940))).map Grid.toRows)
private def box17503_15_gram1113_run32 : Option (Grid 11) := box17503_15_gram1113_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1113_run32_eq : (box17503_15_gram1113_run24.bind (run row17503Orientation.signs 5 0xa092a04192a0a980a940)) = box17503_15_gram1113_run32 := by decide +kernel

private theorem box17503_15_gram1113_run : box17503_15_gram1111_right.bind (run row17503Orientation.signs 37 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0a251904151a850a8918484a1a0814081) = box17503_15_gram1113_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0a251904151a850a8918484a1a0814081 box17503_15_gram1113_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0 box17503_15_gram1113_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a0 box17503_15_gram1113_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285 box17503_15_gram1113_run24_eq (box17503_15_gram1113_run32_eq))))

def box17503_15_gram1113 : Tree 11 := .close 37 0xa092a04192a0a980a9404098908490a2905292a184a0a980a285908491a2905292a1a981408182a021a09580a2859184908484a082a0a28582a0a251904151a850a8918484a1a0814081
private theorem box17503_15_gram1113_checked : box17503_15_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1111_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1113_run (by decide +kernel)

def box17503_15_gram1111 : Tree 11 := .split 3 0x91a451a484a1 8 10 (-115145091884018) box17503_15_gram1112 box17503_15_gram1113
private theorem box17503_15_gram1111_checked : box17503_15_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1107_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1111_run box17503_15_gram1111_left_eq box17503_15_gram1111_right_eq box17503_15_gram1112_checked box17503_15_gram1113_checked

def box17503_15_gram1107 : Tree 11 := .split 3 0xa04140818031 1 10 (115145091884018) box17503_15_gram1108 box17503_15_gram1111
private theorem box17503_15_gram1107_checked : box17503_15_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1106_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1107_run box17503_15_gram1107_left_eq box17503_15_gram1107_right_eq box17503_15_gram1108_checked box17503_15_gram1111_checked

private def box17503_15_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1106_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1114_run0 : Option (Grid 11) := box17503_15_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1114_run0_eq : (box17503_15_gram1106_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1114_run0 := by decide +kernel

private theorem box17503_15_gram1114_run : box17503_15_gram1106_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1114_run0 :=
  box17503_15_gram1114_run0_eq

private def box17503_15_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1114_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1114_left : Option (Grid 11) := box17503_15_gram1114_leftRows.map Grid.ofRows
private theorem box17503_15_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1114_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1114_left := by decide +kernel

private def box17503_15_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1114_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1114_right : Option (Grid 11) := box17503_15_gram1114_rightRows.map Grid.ofRows
private theorem box17503_15_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1114_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1114_right := by decide +kernel

private def box17503_15_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1114_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_15_gram1115_run0 : Option (Grid 11) := box17503_15_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1115_run0_eq : (box17503_15_gram1114_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_15_gram1115_run0 := by decide +kernel

private theorem box17503_15_gram1115_run : box17503_15_gram1114_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_15_gram1115_run0 :=
  box17503_15_gram1115_run0_eq

private def box17503_15_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1115_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1115_left : Option (Grid 11) := box17503_15_gram1115_leftRows.map Grid.ofRows
private theorem box17503_15_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1115_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1115_left := by decide +kernel

private def box17503_15_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1115_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1115_right : Option (Grid 11) := box17503_15_gram1115_rightRows.map Grid.ofRows
private theorem box17503_15_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1115_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1115_right := by decide +kernel

private theorem box17503_15_gram1116_run : box17503_15_gram1115_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1115_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1115_left

private def box17503_15_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1115_left 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1116_left : Option (Grid 11) := box17503_15_gram1116_leftRows.map Grid.ofRows
private theorem box17503_15_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1115_left 0 0 1 8 (141423225660397) false = box17503_15_gram1116_left := by decide +kernel

private def box17503_15_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1115_left 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1116_right : Option (Grid 11) := box17503_15_gram1116_rightRows.map Grid.ofRows
private theorem box17503_15_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1115_left 0 0 1 8 (141423225660397) true = box17503_15_gram1116_right := by decide +kernel

private def box17503_15_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1116_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a2519031215053a851a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_15_gram1117_run0 : Option (Grid 11) := box17503_15_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1117_run0_eq : (box17503_15_gram1116_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a2519031215053a851a850a8918484a19381a0818031)) = box17503_15_gram1117_run0 := by decide +kernel

private def box17503_15_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1117_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a25190312150))).map Grid.toRows)
private def box17503_15_gram1117_run8 : Option (Grid 11) := box17503_15_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1117_run8_eq : (box17503_15_gram1117_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a25190312150)) = box17503_15_gram1117_run8 := by decide +kernel

private def box17503_15_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1117_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a09543))).map Grid.toRows)
private def box17503_15_gram1117_run16 : Option (Grid 11) := box17503_15_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1117_run16_eq : (box17503_15_gram1117_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a285908182a09543)) = box17503_15_gram1117_run16 := by decide +kernel

private def box17503_15_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1117_run16.bind (run row17503Orientation.signs 3 0x8410409890a2))).map Grid.toRows)
private def box17503_15_gram1117_run24 : Option (Grid 11) := box17503_15_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1117_run24_eq : (box17503_15_gram1117_run16.bind (run row17503Orientation.signs 3 0x8410409890a2)) = box17503_15_gram1117_run24 := by decide +kernel

private theorem box17503_15_gram1117_run : box17503_15_gram1116_left.bind (run row17503Orientation.signs 27 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a2519031215053a851a850a8918484a19381a0818031) = box17503_15_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a2519031215053a851a850a8918484a19381a0818031 box17503_15_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a25190312150 box17503_15_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890a2905292a121a0a980a285908182a09543 box17503_15_gram1117_run16_eq (box17503_15_gram1117_run24_eq)))

def box17503_15_gram1117 : Tree 11 := .close 27 0x8410409890a2905292a121a0a980a285908182a0954354a190a1a98143814081a2519031215053a851a850a8918484a19381a0818031
private theorem box17503_15_gram1117_checked : box17503_15_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1117_run (by decide +kernel)

private def box17503_15_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1116_right.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a891a851a850a8908384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram1118_run0 : Option (Grid 11) := box17503_15_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1118_run0_eq : (box17503_15_gram1116_right.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a891a851a850a8908384a19381a0818031)) = box17503_15_gram1118_run0 := by decide +kernel

private def box17503_15_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1118_run0.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a8))).map Grid.toRows)
private def box17503_15_gram1118_run8 : Option (Grid 11) := box17503_15_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1118_run8_eq : (box17503_15_gram1118_run0.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a8)) = box17503_15_gram1118_run8 := by decide +kernel

private def box17503_15_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1118_run8.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084))).map Grid.toRows)
private def box17503_15_gram1118_run16 : Option (Grid 11) := box17503_15_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1118_run16_eq : (box17503_15_gram1118_run8.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084)) = box17503_15_gram1118_run16 := by decide +kernel

private def box17503_15_gram1118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1118_run16.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a29052))).map Grid.toRows)
private def box17503_15_gram1118_run24 : Option (Grid 11) := box17503_15_gram1118_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1118_run24_eq : (box17503_15_gram1118_run16.bind (run row17503Orientation.signs 8 0x109891a4809490a2a941a041a9809180409890a29052)) = box17503_15_gram1118_run24 := by decide +kernel

private def box17503_15_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1118_run24.bind (run row17503Orientation.signs 3 0x109891a48094))).map Grid.toRows)
private def box17503_15_gram1118_run32 : Option (Grid 11) := box17503_15_gram1118_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1118_run32_eq : (box17503_15_gram1118_run24.bind (run row17503Orientation.signs 3 0x109891a48094)) = box17503_15_gram1118_run32 := by decide +kernel

private theorem box17503_15_gram1118_run : box17503_15_gram1116_right.bind (run row17503Orientation.signs 35 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a891a851a850a8908384a19381a0818031) = box17503_15_gram1118_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a891a851a850a8908384a19381a0818031 box17503_15_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a8 box17503_15_gram1118_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084 box17503_15_gram1118_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x109891a4809490a2a941a041a9809180409890a29052 box17503_15_gram1118_run24_eq (box17503_15_gram1118_run32_eq))))

def box17503_15_gram1118 : Tree 11 := .close 35 0x109891a4809490a2a941a041a9809180409890a2905292a121a0a28582a0a28582a0a9809084954354a190a1a98143814081a25153a891a851a850a8908384a19381a0818031
private theorem box17503_15_gram1118_checked : box17503_15_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1118_run (by decide +kernel)

def box17503_15_gram1116 : Tree 11 := .split 0 0x0 1 8 (141423225660397) box17503_15_gram1117 box17503_15_gram1118
private theorem box17503_15_gram1116_checked : box17503_15_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1115_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1116_run box17503_15_gram1116_left_eq box17503_15_gram1116_right_eq box17503_15_gram1117_checked box17503_15_gram1118_checked

private def box17503_15_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1115_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a154a1a25175a853a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1119_run0 : Option (Grid 11) := box17503_15_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1119_run0_eq : (box17503_15_gram1115_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a154a1a25175a853a891a851a884a1a381a081)) = box17503_15_gram1119_run0 := by decide +kernel

private def box17503_15_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1119_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a154a1))).map Grid.toRows)
private def box17503_15_gram1119_run8 : Option (Grid 11) := box17503_15_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1119_run8_eq : (box17503_15_gram1119_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a154a1)) = box17503_15_gram1119_run8 := by decide +kernel

private def box17503_15_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1119_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram1119_run16 : Option (Grid 11) := box17503_15_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1119_run16_eq : (box17503_15_gram1119_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram1119_run16 := by decide +kernel

private theorem box17503_15_gram1119_run : box17503_15_gram1115_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a28582a0a28582a087a575a154a1a25175a853a891a851a884a1a381a081) = box17503_15_gram1119_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a087a575a154a1a25175a853a891a851a884a1a381a081 box17503_15_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a087a575a154a1 box17503_15_gram1119_run8_eq (box17503_15_gram1119_run16_eq))

private def box17503_15_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1119_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1119_left : Option (Grid 11) := box17503_15_gram1119_leftRows.map Grid.ofRows
private theorem box17503_15_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1119_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1119_left := by decide +kernel

private def box17503_15_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1119_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1119_right : Option (Grid 11) := box17503_15_gram1119_rightRows.map Grid.ofRows
private theorem box17503_15_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1119_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1119_right := by decide +kernel

private def box17503_15_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1119_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0918487a184a1a081))).map Grid.toRows)
private def box17503_15_gram1120_run0 : Option (Grid 11) := box17503_15_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1120_run0_eq : (box17503_15_gram1119_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0918487a184a1a081)) = box17503_15_gram1120_run0 := by decide +kernel

private def box17503_15_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1120_run0.bind (run row17503Orientation.signs 6 0x21a7219772969276976292a1))).map Grid.toRows)
private def box17503_15_gram1120_run8 : Option (Grid 11) := box17503_15_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1120_run8_eq : (box17503_15_gram1120_run0.bind (run row17503Orientation.signs 6 0x21a7219772969276976292a1)) = box17503_15_gram1120_run8 := by decide +kernel

private theorem box17503_15_gram1120_run : box17503_15_gram1119_left.bind (run row17503Orientation.signs 14 0x21a7219772969276976292a172a1a981978121a0918487a184a1a081) = box17503_15_gram1120_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276976292a172a1a981978121a0918487a184a1a081 box17503_15_gram1120_run0_eq (box17503_15_gram1120_run8_eq)

def box17503_15_gram1120 : Tree 11 := .close 14 0x21a7219772969276976292a172a1a981978121a0918487a184a1a081
private theorem box17503_15_gram1120_checked : box17503_15_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1119_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1120_run (by decide +kernel)

private def box17503_15_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1119_right.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a891849083954384a193814381a0818031))).map Grid.toRows)
private def box17503_15_gram1121_run0 : Option (Grid 11) := box17503_15_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1121_run0_eq : (box17503_15_gram1119_right.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a891849083954384a193814381a0818031)) = box17503_15_gram1121_run0 := by decide +kernel

private def box17503_15_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1121_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a8))).map Grid.toRows)
private def box17503_15_gram1121_run8 : Option (Grid 11) := box17503_15_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1121_run8_eq : (box17503_15_gram1121_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a8)) = box17503_15_gram1121_run8 := by decide +kernel

private def box17503_15_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1121_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a98091804098))).map Grid.toRows)
private def box17503_15_gram1121_run16 : Option (Grid 11) := box17503_15_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1121_run16_eq : (box17503_15_gram1121_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a98091804098)) = box17503_15_gram1121_run16 := by decide +kernel

private theorem box17503_15_gram1121_run : box17503_15_gram1119_right.bind (run row17503Orientation.signs 24 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a891849083954384a193814381a0818031) = box17503_15_gram1121_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a891849083954384a193814381a0818031 box17503_15_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a8 box17503_15_gram1121_run8_eq (box17503_15_gram1121_run16_eq))

def box17503_15_gram1121 : Tree 11 := .close 24 0xa09292a190a1a941a041a9809180409891a290a2905292a190a1a98121a050a891849083954384a193814381a0818031
private theorem box17503_15_gram1121_checked : box17503_15_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1119_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1121_run (by decide +kernel)

def box17503_15_gram1119 : Tree 11 := .split 19 0xa28582a0a28582a0a28582a0a28582a087a575a154a1a25175a853a891a851a884a1a381a081 1 8 (141423225660397) box17503_15_gram1120 box17503_15_gram1121
private theorem box17503_15_gram1119_checked : box17503_15_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1115_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1119_run box17503_15_gram1119_left_eq box17503_15_gram1119_right_eq box17503_15_gram1120_checked box17503_15_gram1121_checked

def box17503_15_gram1115 : Tree 11 := .split 2 0xa031a381 8 10 (-115145091884018) box17503_15_gram1116 box17503_15_gram1119
private theorem box17503_15_gram1115_checked : box17503_15_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1115_run box17503_15_gram1115_left_eq box17503_15_gram1115_right_eq box17503_15_gram1116_checked box17503_15_gram1119_checked

private def box17503_15_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1114_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_15_gram1122_run0 : Option (Grid 11) := box17503_15_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1122_run0_eq : (box17503_15_gram1114_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_15_gram1122_run0 := by decide +kernel

private theorem box17503_15_gram1122_run : box17503_15_gram1114_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_15_gram1122_run0 :=
  box17503_15_gram1122_run0_eq

private def box17503_15_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1122_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1122_left : Option (Grid 11) := box17503_15_gram1122_leftRows.map Grid.ofRows
private theorem box17503_15_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1122_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1122_left := by decide +kernel

private def box17503_15_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1122_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1122_right : Option (Grid 11) := box17503_15_gram1122_rightRows.map Grid.ofRows
private theorem box17503_15_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1122_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1122_right := by decide +kernel

private def box17503_15_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1122_left.bind (run row17503Orientation.signs 5 0xa031903191a8a285a381))).map Grid.toRows)
private def box17503_15_gram1123_run0 : Option (Grid 11) := box17503_15_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1123_run0_eq : (box17503_15_gram1122_left.bind (run row17503Orientation.signs 5 0xa031903191a8a285a381)) = box17503_15_gram1123_run0 := by decide +kernel

private theorem box17503_15_gram1123_run : box17503_15_gram1122_left.bind (run row17503Orientation.signs 5 0xa031903191a8a285a381) = box17503_15_gram1123_run0 :=
  box17503_15_gram1123_run0_eq

private def box17503_15_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1123_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1123_left : Option (Grid 11) := box17503_15_gram1123_leftRows.map Grid.ofRows
private theorem box17503_15_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1123_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1123_left := by decide +kernel

private def box17503_15_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1123_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1123_right : Option (Grid 11) := box17503_15_gram1123_rightRows.map Grid.ofRows
private theorem box17503_15_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1123_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1123_right := by decide +kernel

private def box17503_15_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1123_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a0958050a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1124_run0 : Option (Grid 11) := box17503_15_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1124_run0_eq : (box17503_15_gram1123_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a0958050a8908484a190a140a1a981a0818031)) = box17503_15_gram1124_run0 := by decide +kernel

private def box17503_15_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1124_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a09580))).map Grid.toRows)
private def box17503_15_gram1124_run8 : Option (Grid 11) := box17503_15_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1124_run8_eq : (box17503_15_gram1124_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a09580)) = box17503_15_gram1124_run8 := by decide +kernel

private def box17503_15_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1124_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1))).map Grid.toRows)
private def box17503_15_gram1124_run16 : Option (Grid 11) := box17503_15_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1124_run16_eq : (box17503_15_gram1124_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1)) = box17503_15_gram1124_run16 := by decide +kernel

private def box17503_15_gram1124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1124_run16.bind (run row17503Orientation.signs 5 0x908490a240a1a941a041))).map Grid.toRows)
private def box17503_15_gram1124_run24 : Option (Grid 11) := box17503_15_gram1124_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1124_run24_eq : (box17503_15_gram1124_run16.bind (run row17503Orientation.signs 5 0x908490a240a1a941a041)) = box17503_15_gram1124_run24 := by decide +kernel

private theorem box17503_15_gram1124_run : box17503_15_gram1123_left.bind (run row17503Orientation.signs 29 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a0958050a8908484a190a140a1a981a0818031) = box17503_15_gram1124_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a0958050a8908484a190a140a1a981a0818031 box17503_15_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a09580 box17503_15_gram1124_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a240a1a941a0418490a98091804098a28590a2905292a1 box17503_15_gram1124_run16_eq (box17503_15_gram1124_run24_eq)))

def box17503_15_gram1124 : Tree 11 := .close 29 0x908490a240a1a941a0418490a98091804098a28590a2905292a182a021a0a28582a0a980a28582a0958050a8908484a190a140a1a981a0818031
private theorem box17503_15_gram1124_checked : box17503_15_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1123_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1124_run (by decide +kernel)

private def box17503_15_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1123_right.bind (run row17503Orientation.signs 8 0x718387a5a28575a182a042a0a285718382a07481a25191a851a887a184a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1125_run0 : Option (Grid 11) := box17503_15_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1125_run0_eq : (box17503_15_gram1123_right.bind (run row17503Orientation.signs 8 0x718387a5a28575a182a042a0a285718382a07481a25191a851a887a184a190a140a1a981a0818031)) = box17503_15_gram1125_run0 := by decide +kernel

private def box17503_15_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1125_run0.bind (run row17503Orientation.signs 8 0x718387a5a28575a182a042a0a285718382a07481a25191a8))).map Grid.toRows)
private def box17503_15_gram1125_run8 : Option (Grid 11) := box17503_15_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1125_run8_eq : (box17503_15_gram1125_run0.bind (run row17503Orientation.signs 8 0x718387a5a28575a182a042a0a285718382a07481a25191a8)) = box17503_15_gram1125_run8 := by decide +kernel

private def box17503_15_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1125_run8.bind (run row17503Orientation.signs 4 0x718387a5a28575a1))).map Grid.toRows)
private def box17503_15_gram1125_run16 : Option (Grid 11) := box17503_15_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1125_run16_eq : (box17503_15_gram1125_run8.bind (run row17503Orientation.signs 4 0x718387a5a28575a1)) = box17503_15_gram1125_run16 := by decide +kernel

private theorem box17503_15_gram1125_run : box17503_15_gram1123_right.bind (run row17503Orientation.signs 20 0x718387a5a28575a182a042a0a285718382a07481a25191a851a887a184a190a140a1a981a0818031) = box17503_15_gram1125_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x718387a5a28575a182a042a0a285718382a07481a25191a851a887a184a190a140a1a981a0818031 box17503_15_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x718387a5a28575a182a042a0a285718382a07481a25191a8 box17503_15_gram1125_run8_eq (box17503_15_gram1125_run16_eq))

private def box17503_15_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1125_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1125_left : Option (Grid 11) := box17503_15_gram1125_leftRows.map Grid.ofRows
private theorem box17503_15_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1125_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1125_left := by decide +kernel

private def box17503_15_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1125_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1125_right : Option (Grid 11) := box17503_15_gram1125_rightRows.map Grid.ofRows
private theorem box17503_15_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1125_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1125_right := by decide +kernel

private def box17503_15_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1125_left.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a851a887a397a175a184a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1126_run0 : Option (Grid 11) := box17503_15_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1126_run0_eq : (box17503_15_gram1125_left.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a851a887a397a175a184a1a381a081a941)) = box17503_15_gram1126_run0 := by decide +kernel

private def box17503_15_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1126_run0.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a8))).map Grid.toRows)
private def box17503_15_gram1126_run8 : Option (Grid 11) := box17503_15_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1126_run8_eq : (box17503_15_gram1126_run0.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a8)) = box17503_15_gram1126_run8 := by decide +kernel

private def box17503_15_gram1126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1126_run8.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a1))).map Grid.toRows)
private def box17503_15_gram1126_run16 : Option (Grid 11) := box17503_15_gram1126_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1126_run16_eq : (box17503_15_gram1126_run8.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a1)) = box17503_15_gram1126_run16 := by decide +kernel

private def box17503_15_gram1126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1126_run16.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a1))).map Grid.toRows)
private def box17503_15_gram1126_run24 : Option (Grid 11) := box17503_15_gram1126_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1126_run24_eq : (box17503_15_gram1126_run16.bind (run row17503Orientation.signs 8 0x42a7729692764276645365926372976297a174a192a172a1)) = box17503_15_gram1126_run24 := by decide +kernel

private def box17503_15_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1126_run24.bind (run row17503Orientation.signs 4 0x42a7729692764276))).map Grid.toRows)
private def box17503_15_gram1126_run32 : Option (Grid 11) := box17503_15_gram1126_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1126_run32_eq : (box17503_15_gram1126_run24.bind (run row17503Orientation.signs 4 0x42a7729692764276)) = box17503_15_gram1126_run32 := by decide +kernel

private theorem box17503_15_gram1126_run : box17503_15_gram1125_left.bind (run row17503Orientation.signs 36 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a851a887a397a175a184a1a381a081a941) = box17503_15_gram1126_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a851a887a397a175a184a1a381a081a941 box17503_15_gram1126_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a8 box17503_15_gram1126_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a1 box17503_15_gram1126_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x42a7729692764276645365926372976297a174a192a172a1 box17503_15_gram1126_run24_eq (box17503_15_gram1126_run32_eq))))

def box17503_15_gram1126 : Tree 11 := .close 36 0x42a7729692764276645365926372976297a174a192a172a121a0321072969276a2857183954387a154a192a14381a251725182a021a053a851a887a397a175a184a1a381a081a941
private theorem box17503_15_gram1126_checked : box17503_15_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1125_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1126_run (by decide +kernel)

private def box17503_15_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1125_right.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a94121a091a851a891a4718387a175a1a081))).map Grid.toRows)
private def box17503_15_gram1127_run0 : Option (Grid 11) := box17503_15_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1127_run0_eq : (box17503_15_gram1125_right.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a94121a091a851a891a4718387a175a1a081)) = box17503_15_gram1127_run0 := by decide +kernel

private def box17503_15_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1127_run0.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a941))).map Grid.toRows)
private def box17503_15_gram1127_run8 : Option (Grid 11) := box17503_15_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1127_run8_eq : (box17503_15_gram1127_run0.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a941)) = box17503_15_gram1127_run8 := by decide +kernel

private def box17503_15_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1127_run8.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296))).map Grid.toRows)
private def box17503_15_gram1127_run16 : Option (Grid 11) := box17503_15_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1127_run16_eq : (box17503_15_gram1127_run8.bind (run row17503Orientation.signs 8 0xa097907390a270a2a09270929072976292a1a271725170317296)) = box17503_15_gram1127_run16 := by decide +kernel

private def box17503_15_gram1127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1127_run16.bind (run row17503Orientation.signs 5 0xa097907390a270a2a092))).map Grid.toRows)
private def box17503_15_gram1127_run24 : Option (Grid 11) := box17503_15_gram1127_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1127_run24_eq : (box17503_15_gram1127_run16.bind (run row17503Orientation.signs 5 0xa097907390a270a2a092)) = box17503_15_gram1127_run24 := by decide +kernel

private theorem box17503_15_gram1127_run : box17503_15_gram1125_right.bind (run row17503Orientation.signs 29 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a94121a091a851a891a4718387a175a1a081) = box17503_15_gram1127_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a94121a091a851a891a4718387a175a1a081 box17503_15_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a941 box17503_15_gram1127_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa097907390a270a2a09270929072976292a1a271725170317296 box17503_15_gram1127_run16_eq (box17503_15_gram1127_run24_eq)))

def box17503_15_gram1127 : Tree 11 := .close 29 0xa097907390a270a2a09270929072976292a1a271725170317296927697a175a192a1938190817251a94121a091a851a891a4718387a175a1a081
private theorem box17503_15_gram1127_checked : box17503_15_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1125_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1127_run (by decide +kernel)

def box17503_15_gram1125 : Tree 11 := .split 20 0x718387a5a28575a182a042a0a285718382a07481a25191a851a887a184a190a140a1a981a0818031 1 10 (121284412105608) box17503_15_gram1126 box17503_15_gram1127
private theorem box17503_15_gram1125_checked : box17503_15_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1123_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1125_run box17503_15_gram1125_left_eq box17503_15_gram1125_right_eq box17503_15_gram1126_checked box17503_15_gram1127_checked

def box17503_15_gram1123 : Tree 11 := .split 5 0xa031903191a8a285a381 1 8 (141423225660397) box17503_15_gram1124 box17503_15_gram1125
private theorem box17503_15_gram1123_checked : box17503_15_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1122_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1123_run box17503_15_gram1123_left_eq box17503_15_gram1123_right_eq box17503_15_gram1124_checked box17503_15_gram1125_checked

private def box17503_15_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1122_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_15_gram1128_run0 : Option (Grid 11) := box17503_15_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1128_run0_eq : (box17503_15_gram1122_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_15_gram1128_run0 := by decide +kernel

private theorem box17503_15_gram1128_run : box17503_15_gram1122_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_15_gram1128_run0 :=
  box17503_15_gram1128_run0_eq

private def box17503_15_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1128_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1128_left : Option (Grid 11) := box17503_15_gram1128_leftRows.map Grid.ofRows
private theorem box17503_15_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1128_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1128_left := by decide +kernel

private def box17503_15_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1128_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1128_right : Option (Grid 11) := box17503_15_gram1128_rightRows.map Grid.ofRows
private theorem box17503_15_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1128_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1128_right := by decide +kernel

private def box17503_15_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1128_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a980a2859543904354a193814381408182a053a850a89184908384a1a0818031))).map Grid.toRows)
private def box17503_15_gram1129_run0 : Option (Grid 11) := box17503_15_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1129_run0_eq : (box17503_15_gram1128_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a980a2859543904354a193814381408182a053a850a89184908384a1a0818031)) = box17503_15_gram1129_run0 := by decide +kernel

private def box17503_15_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1129_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a980a2859543904354a1938143814081))).map Grid.toRows)
private def box17503_15_gram1129_run8 : Option (Grid 11) := box17503_15_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1129_run8_eq : (box17503_15_gram1129_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a980a2859543904354a1938143814081)) = box17503_15_gram1129_run8 := by decide +kernel

private def box17503_15_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1129_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a28582a021a0))).map Grid.toRows)
private def box17503_15_gram1129_run16 : Option (Grid 11) := box17503_15_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1129_run16_eq : (box17503_15_gram1129_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a28582a021a0)) = box17503_15_gram1129_run16 := by decide +kernel

private theorem box17503_15_gram1129_run : box17503_15_gram1128_left.bind (run row17503Orientation.signs 23 0x809490a2905292a1a28582a021a0a980a2859543904354a193814381408182a053a850a89184908384a1a0818031) = box17503_15_gram1129_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a28582a021a0a980a2859543904354a193814381408182a053a850a89184908384a1a0818031 box17503_15_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a28582a021a0a980a2859543904354a1938143814081 box17503_15_gram1129_run8_eq (box17503_15_gram1129_run16_eq))

def box17503_15_gram1129 : Tree 11 := .close 23 0x809490a2905292a1a28582a021a0a980a2859543904354a193814381408182a053a850a89184908384a1a0818031
private theorem box17503_15_gram1129_checked : box17503_15_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1128_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1129_run (by decide +kernel)

private def box17503_15_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1128_right.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a891a851a850a884a190a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1130_run0 : Option (Grid 11) := box17503_15_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1130_run0_eq : (box17503_15_gram1128_right.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a891a851a850a884a190a1a981a0818031)) = box17503_15_gram1130_run0 := by decide +kernel

private def box17503_15_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_run0.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a8))).map Grid.toRows)
private def box17503_15_gram1130_run8 : Option (Grid 11) := box17503_15_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1130_run8_eq : (box17503_15_gram1130_run0.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a8)) = box17503_15_gram1130_run8 := by decide +kernel

private def box17503_15_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_run8.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1130_run16 : Option (Grid 11) := box17503_15_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1130_run16_eq : (box17503_15_gram1130_run8.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0)) = box17503_15_gram1130_run16 := by decide +kernel

private def box17503_15_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_run16.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180))).map Grid.toRows)
private def box17503_15_gram1130_run24 : Option (Grid 11) := box17503_15_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1130_run24_eq : (box17503_15_gram1130_run16.bind (run row17503Orientation.signs 8 0x9543905292a193819180905292a19180905292a19180)) = box17503_15_gram1130_run24 := by decide +kernel

private def box17503_15_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_run24.bind (run row17503Orientation.signs 3 0x9543905292a1))).map Grid.toRows)
private def box17503_15_gram1130_run32 : Option (Grid 11) := box17503_15_gram1130_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1130_run32_eq : (box17503_15_gram1130_run24.bind (run row17503Orientation.signs 3 0x9543905292a1)) = box17503_15_gram1130_run32 := by decide +kernel

private theorem box17503_15_gram1130_run : box17503_15_gram1128_right.bind (run row17503Orientation.signs 35 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a891a851a850a884a190a1a981a0818031) = box17503_15_gram1130_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a891a851a850a884a190a1a981a0818031 box17503_15_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a8 box17503_15_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0 box17503_15_gram1130_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9543905292a193819180905292a19180905292a19180 box17503_15_gram1130_run24_eq (box17503_15_gram1130_run32_eq))))

private def box17503_15_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1130_run32 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1130_left : Option (Grid 11) := box17503_15_gram1130_leftRows.map Grid.ofRows
private theorem box17503_15_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1130_run32 0 0 1 10 (121284412105608) false = box17503_15_gram1130_left := by decide +kernel

private def box17503_15_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1130_run32 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1130_right : Option (Grid 11) := box17503_15_gram1130_rightRows.map Grid.ofRows
private theorem box17503_15_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1130_run32 0 0 1 10 (121284412105608) true = box17503_15_gram1130_right := by decide +kernel

private def box17503_15_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041914040989184908491a290a2905284a192a140a1a081a94121a09180))).map Grid.toRows)
private def box17503_15_gram1131_run0 : Option (Grid 11) := box17503_15_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1131_run0_eq : (box17503_15_gram1130_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041914040989184908491a290a2905284a192a140a1a081a94121a09180)) = box17503_15_gram1131_run0 := by decide +kernel

private def box17503_15_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1131_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041914040989184908491a290a2))).map Grid.toRows)
private def box17503_15_gram1131_run8 : Option (Grid 11) := box17503_15_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1131_run8_eq : (box17503_15_gram1131_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041914040989184908491a290a2)) = box17503_15_gram1131_run8 := by decide +kernel

private def box17503_15_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1131_run8.bind (run row17503Orientation.signs 3 0xa09292a190a1))).map Grid.toRows)
private def box17503_15_gram1131_run16 : Option (Grid 11) := box17503_15_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1131_run16_eq : (box17503_15_gram1131_run8.bind (run row17503Orientation.signs 3 0xa09292a190a1)) = box17503_15_gram1131_run16 := by decide +kernel

private theorem box17503_15_gram1131_run : box17503_15_gram1130_left.bind (run row17503Orientation.signs 19 0xa09292a190a1a941a041914040989184908491a290a2905284a192a140a1a081a94121a09180) = box17503_15_gram1131_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa09292a190a1a941a041914040989184908491a290a2905284a192a140a1a081a94121a09180 box17503_15_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa09292a190a1a941a041914040989184908491a290a2 box17503_15_gram1131_run8_eq (box17503_15_gram1131_run16_eq))

def box17503_15_gram1131 : Tree 11 := .close 19 0xa09292a190a1a941a041914040989184908491a290a2905284a192a140a1a081a94121a09180
private theorem box17503_15_gram1131_checked : box17503_15_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1130_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1131_run (by decide +kernel)

private def box17503_15_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1130_right.bind (run row17503Orientation.signs 8 0x409890a2a94191809184905284a192a140a1a081a941))).map Grid.toRows)
private def box17503_15_gram1132_run0 : Option (Grid 11) := box17503_15_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1132_run0_eq : (box17503_15_gram1130_right.bind (run row17503Orientation.signs 8 0x409890a2a94191809184905284a192a140a1a081a941)) = box17503_15_gram1132_run0 := by decide +kernel

private def box17503_15_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1132_run0.bind (run row17503Orientation.signs 3 0x409890a2a941))).map Grid.toRows)
private def box17503_15_gram1132_run8 : Option (Grid 11) := box17503_15_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1132_run8_eq : (box17503_15_gram1132_run0.bind (run row17503Orientation.signs 3 0x409890a2a941)) = box17503_15_gram1132_run8 := by decide +kernel

private theorem box17503_15_gram1132_run : box17503_15_gram1130_right.bind (run row17503Orientation.signs 11 0x409890a2a94191809184905284a192a140a1a081a941) = box17503_15_gram1132_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x409890a2a94191809184905284a192a140a1a081a941 box17503_15_gram1132_run0_eq (box17503_15_gram1132_run8_eq)

def box17503_15_gram1132 : Tree 11 := .close 11 0x409890a2a94191809184905284a192a140a1a081a941
private theorem box17503_15_gram1132_checked : box17503_15_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1130_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1132_run (by decide +kernel)

def box17503_15_gram1130 : Tree 11 := .split 35 0x9543905292a193819180905292a19180905292a19180905292a19180905292a121a0a28582a0a980a285954354a14381908182a053a891a851a850a884a190a1a981a0818031 1 10 (121284412105608) box17503_15_gram1131 box17503_15_gram1132
private theorem box17503_15_gram1130_checked : box17503_15_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1130_run box17503_15_gram1130_left_eq box17503_15_gram1130_right_eq box17503_15_gram1131_checked box17503_15_gram1132_checked

def box17503_15_gram1128 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (141423225660397) box17503_15_gram1129 box17503_15_gram1130
private theorem box17503_15_gram1128_checked : box17503_15_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1128_run box17503_15_gram1128_left_eq box17503_15_gram1128_right_eq box17503_15_gram1129_checked box17503_15_gram1130_checked

def box17503_15_gram1122 : Tree 11 := .split 3 0x938191a451a4 8 10 (-115145091884018) box17503_15_gram1123 box17503_15_gram1128
private theorem box17503_15_gram1122_checked : box17503_15_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1114_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1122_run box17503_15_gram1122_left_eq box17503_15_gram1122_right_eq box17503_15_gram1123_checked box17503_15_gram1128_checked

def box17503_15_gram1114 : Tree 11 := .split 1 0x8031 1 10 (115145091884018) box17503_15_gram1115 box17503_15_gram1122
private theorem box17503_15_gram1114_checked : box17503_15_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1106_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1114_run box17503_15_gram1114_left_eq box17503_15_gram1114_right_eq box17503_15_gram1115_checked box17503_15_gram1122_checked

def box17503_15_gram1106 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1107 box17503_15_gram1114
theorem box17503_15_gram1106_checked : box17503_15_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1066_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1106_run box17503_15_gram1106_left_eq box17503_15_gram1106_right_eq box17503_15_gram1107_checked box17503_15_gram1114_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

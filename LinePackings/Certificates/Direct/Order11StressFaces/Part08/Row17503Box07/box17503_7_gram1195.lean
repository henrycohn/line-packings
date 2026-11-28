module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1195_run : box17503_7_gram1169_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1169_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1169_right

private def box17503_7_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1169_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1195_left : Option (Grid 11) := box17503_7_gram1195_leftRows.map Grid.ofRows
private theorem box17503_7_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1169_right 0 0 1 8 (123978338667382) false = box17503_7_gram1195_left := by decide +kernel

private def box17503_7_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1169_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1195_right : Option (Grid 11) := box17503_7_gram1195_rightRows.map Grid.ofRows
private theorem box17503_7_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1169_right 0 0 1 8 (123978338667382) true = box17503_7_gram1195_right := by decide +kernel

private def box17503_7_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1195_left.bind (run row17503Orientation.signs 8 0x9084904151a4918484a040a1a0818031))).map Grid.toRows)
private def box17503_7_gram1196_run0 : Option (Grid 11) := box17503_7_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1196_run0_eq : (box17503_7_gram1195_left.bind (run row17503Orientation.signs 8 0x9084904151a4918484a040a1a0818031)) = box17503_7_gram1196_run0 := by decide +kernel

private theorem box17503_7_gram1196_run : box17503_7_gram1195_left.bind (run row17503Orientation.signs 8 0x9084904151a4918484a040a1a0818031) = box17503_7_gram1196_run0 :=
  box17503_7_gram1196_run0_eq

private def box17503_7_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1196_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1196_left : Option (Grid 11) := box17503_7_gram1196_leftRows.map Grid.ofRows
private theorem box17503_7_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1196_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1196_left := by decide +kernel

private def box17503_7_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1196_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1196_right : Option (Grid 11) := box17503_7_gram1196_rightRows.map Grid.ofRows
private theorem box17503_7_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1196_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1196_right := by decide +kernel

private def box17503_7_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1196_left.bind (run row17503Orientation.signs 8 0x84104098905292a121a09580a285a98182a0a2859184908484a082a0a25050a840a1a081))).map Grid.toRows)
private def box17503_7_gram1197_run0 : Option (Grid 11) := box17503_7_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1197_run0_eq : (box17503_7_gram1196_left.bind (run row17503Orientation.signs 8 0x84104098905292a121a09580a285a98182a0a2859184908484a082a0a25050a840a1a081)) = box17503_7_gram1197_run0 := by decide +kernel

private def box17503_7_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1197_run0.bind (run row17503Orientation.signs 8 0x84104098905292a121a09580a285a98182a0a285))).map Grid.toRows)
private def box17503_7_gram1197_run8 : Option (Grid 11) := box17503_7_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1197_run8_eq : (box17503_7_gram1197_run0.bind (run row17503Orientation.signs 8 0x84104098905292a121a09580a285a98182a0a285)) = box17503_7_gram1197_run8 := by decide +kernel

private def box17503_7_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1197_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_7_gram1197_run16 : Option (Grid 11) := box17503_7_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1197_run16_eq : (box17503_7_gram1197_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_7_gram1197_run16 := by decide +kernel

private theorem box17503_7_gram1197_run : box17503_7_gram1196_left.bind (run row17503Orientation.signs 18 0x84104098905292a121a09580a285a98182a0a2859184908484a082a0a25050a840a1a081) = box17503_7_gram1197_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84104098905292a121a09580a285a98182a0a2859184908484a082a0a25050a840a1a081 box17503_7_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905292a121a09580a285a98182a0a285 box17503_7_gram1197_run8_eq (box17503_7_gram1197_run16_eq))

def box17503_7_gram1197 : Tree 11 := .close 18 0x84104098905292a121a09580a285a98182a0a2859184908484a082a0a25050a840a1a081
private theorem box17503_7_gram1197_checked : box17503_7_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1196_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1197_run (by decide +kernel)

private def box17503_7_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1196_right.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a25184a0431051a850a851a454a140a1a041))).map Grid.toRows)
private def box17503_7_gram1198_run0 : Option (Grid 11) := box17503_7_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run0_eq : (box17503_7_gram1196_right.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a25184a0431051a850a851a454a140a1a041)) = box17503_7_gram1198_run0 := by decide +kernel

private def box17503_7_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1198_run0.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a251))).map Grid.toRows)
private def box17503_7_gram1198_run8 : Option (Grid 11) := box17503_7_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run8_eq : (box17503_7_gram1198_run0.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a251)) = box17503_7_gram1198_run8 := by decide +kernel

private def box17503_7_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1198_run8.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a980))).map Grid.toRows)
private def box17503_7_gram1198_run16 : Option (Grid 11) := box17503_7_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run16_eq : (box17503_7_gram1198_run8.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a980)) = box17503_7_gram1198_run16 := by decide +kernel

private def box17503_7_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1198_run16.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a8))).map Grid.toRows)
private def box17503_7_gram1198_run24 : Option (Grid 11) := box17503_7_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run24_eq : (box17503_7_gram1198_run16.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a8)) = box17503_7_gram1198_run24 := by decide +kernel

private def box17503_7_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1198_run24.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4))).map Grid.toRows)
private def box17503_7_gram1198_run32 : Option (Grid 11) := box17503_7_gram1198_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run32_eq : (box17503_7_gram1198_run24.bind (run row17503Orientation.signs 8 0xa0949052a042923121a0a92032104298a28521a4)) = box17503_7_gram1198_run32 := by decide +kernel

private def box17503_7_gram1198_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1198_run32.bind (run row17503Orientation.signs 2 0xa0949052))).map Grid.toRows)
private def box17503_7_gram1198_run40 : Option (Grid 11) := box17503_7_gram1198_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1198_run40_eq : (box17503_7_gram1198_run32.bind (run row17503Orientation.signs 2 0xa0949052)) = box17503_7_gram1198_run40 := by decide +kernel

private theorem box17503_7_gram1198_run : box17503_7_gram1196_right.bind (run row17503Orientation.signs 42 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a25184a0431051a850a851a454a140a1a041) = box17503_7_gram1198_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a25184a0431051a850a851a454a140a1a041 box17503_7_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a251 box17503_7_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a980 box17503_7_gram1198_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a8 box17503_7_gram1198_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa0949052a042923121a0a92032104298a28521a4 box17503_7_gram1198_run32_eq (box17503_7_gram1198_run40_eq)))))

def box17503_7_gram1198 : Tree 11 := .close 42 0xa0949052a042923121a0a92032104298a28521a4829492439582905242a021a0324032a84298a285928582a042a0a28582a0a9809580a2859381908182a091844381a25184a0431051a850a851a454a140a1a041
private theorem box17503_7_gram1198_checked : box17503_7_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1196_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1198_run (by decide +kernel)

def box17503_7_gram1196 : Tree 11 := .split 8 0x9084904151a4918484a040a1a0818031 1 10 (159642561373885) box17503_7_gram1197 box17503_7_gram1198
private theorem box17503_7_gram1196_checked : box17503_7_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1196_run box17503_7_gram1196_left_eq box17503_7_gram1196_right_eq box17503_7_gram1197_checked box17503_7_gram1198_checked

private def box17503_7_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1195_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1199_run0 : Option (Grid 11) := box17503_7_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1199_run0_eq : (box17503_7_gram1195_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1199_run0 := by decide +kernel

private theorem box17503_7_gram1199_run : box17503_7_gram1195_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1199_run0 :=
  box17503_7_gram1199_run0_eq

private def box17503_7_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1199_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1199_left : Option (Grid 11) := box17503_7_gram1199_leftRows.map Grid.ofRows
private theorem box17503_7_gram1199_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1199_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1199_left := by decide +kernel

private def box17503_7_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1199_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1199_right : Option (Grid 11) := box17503_7_gram1199_rightRows.map Grid.ofRows
private theorem box17503_7_gram1199_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1199_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1199_right := by decide +kernel

private def box17503_7_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1199_left.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_7_gram1200_run0 : Option (Grid 11) := box17503_7_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1200_run0_eq : (box17503_7_gram1199_left.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_7_gram1200_run0 := by decide +kernel

private theorem box17503_7_gram1200_run : box17503_7_gram1199_left.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_7_gram1200_run0 :=
  box17503_7_gram1200_run0_eq

private def box17503_7_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1200_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1200_left : Option (Grid 11) := box17503_7_gram1200_leftRows.map Grid.ofRows
private theorem box17503_7_gram1200_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1200_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1200_left := by decide +kernel

private def box17503_7_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1200_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1200_right : Option (Grid 11) := box17503_7_gram1200_rightRows.map Grid.ofRows
private theorem box17503_7_gram1200_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1200_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1200_right := by decide +kernel

private def box17503_7_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1200_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a054a1a25153a851a8a381))).map Grid.toRows)
private def box17503_7_gram1201_run0 : Option (Grid 11) := box17503_7_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1201_run0_eq : (box17503_7_gram1200_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a054a1a25153a851a8a381)) = box17503_7_gram1201_run0 := by decide +kernel

private def box17503_7_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1201_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_7_gram1201_run8 : Option (Grid 11) := box17503_7_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1201_run8_eq : (box17503_7_gram1201_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_7_gram1201_run8 := by decide +kernel

private theorem box17503_7_gram1201_run : box17503_7_gram1200_left.bind (run row17503Orientation.signs 10 0xa28582a0a28591a482a054a1a25153a851a8a381) = box17503_7_gram1201_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28591a482a054a1a25153a851a8a381 box17503_7_gram1201_run0_eq (box17503_7_gram1201_run8_eq)

private def box17503_7_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1201_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1201_left : Option (Grid 11) := box17503_7_gram1201_leftRows.map Grid.ofRows
private theorem box17503_7_gram1201_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1201_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1201_left := by decide +kernel

private def box17503_7_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1201_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1201_right : Option (Grid 11) := box17503_7_gram1201_rightRows.map Grid.ofRows
private theorem box17503_7_gram1201_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1201_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1201_right := by decide +kernel

private def box17503_7_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1201_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a891849083954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1202_run0 : Option (Grid 11) := box17503_7_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1202_run0_eq : (box17503_7_gram1201_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a891849083954384a193814381a0818031)) = box17503_7_gram1202_run0 := by decide +kernel

private def box17503_7_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1202_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a8))).map Grid.toRows)
private def box17503_7_gram1202_run8 : Option (Grid 11) := box17503_7_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1202_run8_eq : (box17503_7_gram1202_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a8)) = box17503_7_gram1202_run8 := by decide +kernel

private def box17503_7_gram1202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1202_run8.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_7_gram1202_run16 : Option (Grid 11) := box17503_7_gram1202_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1202_run16_eq : (box17503_7_gram1202_run8.bind (run row17503Orientation.signs 1 0x4310)) = box17503_7_gram1202_run16 := by decide +kernel

private theorem box17503_7_gram1202_run : box17503_7_gram1201_left.bind (run row17503Orientation.signs 17 0x43104098905292a1a9814381408121a050a891849083954384a193814381a0818031) = box17503_7_gram1202_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x43104098905292a1a9814381408121a050a891849083954384a193814381a0818031 box17503_7_gram1202_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x43104098905292a1a9814381408121a050a8 box17503_7_gram1202_run8_eq (box17503_7_gram1202_run16_eq))

def box17503_7_gram1202 : Tree 11 := .close 17 0x43104098905292a1a9814381408121a050a891849083954384a193814381a0818031
private theorem box17503_7_gram1202_checked : box17503_7_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1201_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1202_run (by decide +kernel)

private def box17503_7_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1201_right.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_7_gram1203_run0 : Option (Grid 11) := box17503_7_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1203_run0_eq : (box17503_7_gram1201_right.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a08140818031)) = box17503_7_gram1203_run0 := by decide +kernel

private def box17503_7_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1203_run0.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a8))).map Grid.toRows)
private def box17503_7_gram1203_run8 : Option (Grid 11) := box17503_7_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1203_run8_eq : (box17503_7_gram1203_run0.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a8)) = box17503_7_gram1203_run8 := by decide +kernel

private def box17503_7_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1203_run8.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a9439543))).map Grid.toRows)
private def box17503_7_gram1203_run16 : Option (Grid 11) := box17503_7_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1203_run16_eq : (box17503_7_gram1203_run8.bind (run row17503Orientation.signs 8 0x4392934242a132402130321032a921a993a84298a2859285a9439543)) = box17503_7_gram1203_run16 := by decide +kernel

private def box17503_7_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1203_run16.bind (run row17503Orientation.signs 6 0x4392934242a1324021303210))).map Grid.toRows)
private def box17503_7_gram1203_run24 : Option (Grid 11) := box17503_7_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1203_run24_eq : (box17503_7_gram1203_run16.bind (run row17503Orientation.signs 6 0x4392934242a1324021303210)) = box17503_7_gram1203_run24 := by decide +kernel

private theorem box17503_7_gram1203_run : box17503_7_gram1201_right.bind (run row17503Orientation.signs 30 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a08140818031) = box17503_7_gram1203_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a08140818031 box17503_7_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a8 box17503_7_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934242a132402130321032a921a993a84298a2859285a9439543 box17503_7_gram1203_run16_eq (box17503_7_gram1203_run24_eq)))

def box17503_7_gram1203 : Tree 11 := .close 30 0x4392934242a132402130321032a921a993a84298a2859285a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a08140818031
private theorem box17503_7_gram1203_checked : box17503_7_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1201_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1203_run (by decide +kernel)

def box17503_7_gram1201 : Tree 11 := .split 10 0xa28582a0a28591a482a054a1a25153a851a8a381 1 8 (136258057965871) box17503_7_gram1202 box17503_7_gram1203
private theorem box17503_7_gram1201_checked : box17503_7_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1200_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1201_run box17503_7_gram1201_left_eq box17503_7_gram1201_right_eq box17503_7_gram1202_checked box17503_7_gram1203_checked

private def box17503_7_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1200_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_7_gram1204_run0 : Option (Grid 11) := box17503_7_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1204_run0_eq : (box17503_7_gram1200_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a8918484a1a381a081)) = box17503_7_gram1204_run0 := by decide +kernel

private def box17503_7_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1204_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1))).map Grid.toRows)
private def box17503_7_gram1204_run8 : Option (Grid 11) := box17503_7_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1204_run8_eq : (box17503_7_gram1204_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1)) = box17503_7_gram1204_run8 := by decide +kernel

private theorem box17503_7_gram1204_run : box17503_7_gram1200_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a054a1a251904153a851a8918484a1a381a081) = box17503_7_gram1204_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a054a1a251904153a851a8918484a1a381a081 box17503_7_gram1204_run0_eq (box17503_7_gram1204_run8_eq)

private def box17503_7_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1204_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1204_left : Option (Grid 11) := box17503_7_gram1204_leftRows.map Grid.ofRows
private theorem box17503_7_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1204_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1204_left := by decide +kernel

private def box17503_7_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1204_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1204_right : Option (Grid 11) := box17503_7_gram1204_rightRows.map Grid.ofRows
private theorem box17503_7_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1204_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1204_right := by decide +kernel

private def box17503_7_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1204_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a140a193814381a081))).map Grid.toRows)
private def box17503_7_gram1205_run0 : Option (Grid 11) := box17503_7_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1205_run0_eq : (box17503_7_gram1204_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a140a193814381a081)) = box17503_7_gram1205_run0 := by decide +kernel

private def box17503_7_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1205_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_7_gram1205_run8 : Option (Grid 11) := box17503_7_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1205_run8_eq : (box17503_7_gram1205_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0)) = box17503_7_gram1205_run8 := by decide +kernel

private theorem box17503_7_gram1205_run : box17503_7_gram1204_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408184a021a050a89184954384a140a193814381a081) = box17503_7_gram1205_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408184a021a050a89184954384a140a193814381a081 box17503_7_gram1205_run0_eq (box17503_7_gram1205_run8_eq)

def box17503_7_gram1205 : Tree 11 := .close 15 0x8094905292a1a981408184a021a050a89184954384a140a193814381a081
private theorem box17503_7_gram1205_checked : box17503_7_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1204_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1205_run (by decide +kernel)

private def box17503_7_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1204_right.bind (run row17503Orientation.signs 8 0x431040989052438150a89285954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1206_run0 : Option (Grid 11) := box17503_7_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1206_run0_eq : (box17503_7_gram1204_right.bind (run row17503Orientation.signs 8 0x431040989052438150a89285954384a140a193814381a0818031)) = box17503_7_gram1206_run0 := by decide +kernel

private def box17503_7_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1206_run0.bind (run row17503Orientation.signs 5 0x431040989052438150a8))).map Grid.toRows)
private def box17503_7_gram1206_run8 : Option (Grid 11) := box17503_7_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1206_run8_eq : (box17503_7_gram1206_run0.bind (run row17503Orientation.signs 5 0x431040989052438150a8)) = box17503_7_gram1206_run8 := by decide +kernel

private theorem box17503_7_gram1206_run : box17503_7_gram1204_right.bind (run row17503Orientation.signs 13 0x431040989052438150a89285954384a140a193814381a0818031) = box17503_7_gram1206_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x431040989052438150a89285954384a140a193814381a0818031 box17503_7_gram1206_run0_eq (box17503_7_gram1206_run8_eq)

def box17503_7_gram1206 : Tree 11 := .close 13 0x431040989052438150a89285954384a140a193814381a0818031
private theorem box17503_7_gram1206_checked : box17503_7_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1204_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1206_run (by decide +kernel)

def box17503_7_gram1204 : Tree 11 := .split 13 0xa28582a0a28582a054a1a251904153a851a8918484a1a381a081 1 8 (136258057965871) box17503_7_gram1205 box17503_7_gram1206
private theorem box17503_7_gram1204_checked : box17503_7_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1200_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1204_run box17503_7_gram1204_left_eq box17503_7_gram1204_right_eq box17503_7_gram1205_checked box17503_7_gram1206_checked

def box17503_7_gram1200 : Tree 11 := .split 2 0x51a4a081 8 10 (-58271646482077) box17503_7_gram1201 box17503_7_gram1204
private theorem box17503_7_gram1200_checked : box17503_7_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1199_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1200_run box17503_7_gram1200_left_eq box17503_7_gram1200_right_eq box17503_7_gram1201_checked box17503_7_gram1204_checked

private def box17503_7_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1199_right.bind (run row17503Orientation.signs 3 0x51a4a081a041))).map Grid.toRows)
private def box17503_7_gram1207_run0 : Option (Grid 11) := box17503_7_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1207_run0_eq : (box17503_7_gram1199_right.bind (run row17503Orientation.signs 3 0x51a4a081a041)) = box17503_7_gram1207_run0 := by decide +kernel

private theorem box17503_7_gram1207_run : box17503_7_gram1199_right.bind (run row17503Orientation.signs 3 0x51a4a081a041) = box17503_7_gram1207_run0 :=
  box17503_7_gram1207_run0_eq

private def box17503_7_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1207_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1207_left : Option (Grid 11) := box17503_7_gram1207_leftRows.map Grid.ofRows
private theorem box17503_7_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1207_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1207_left := by decide +kernel

private def box17503_7_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1207_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1207_right : Option (Grid 11) := box17503_7_gram1207_rightRows.map Grid.ofRows
private theorem box17503_7_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1207_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1207_right := by decide +kernel

private def box17503_7_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1207_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a25151a8))).map Grid.toRows)
private def box17503_7_gram1208_run0 : Option (Grid 11) := box17503_7_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1208_run0_eq : (box17503_7_gram1207_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a25151a8)) = box17503_7_gram1208_run0 := by decide +kernel

private def box17503_7_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1208_run0.bind (run row17503Orientation.signs 3 0xa28591a4a981))).map Grid.toRows)
private def box17503_7_gram1208_run8 : Option (Grid 11) := box17503_7_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1208_run8_eq : (box17503_7_gram1208_run0.bind (run row17503Orientation.signs 3 0xa28591a4a981)) = box17503_7_gram1208_run8 := by decide +kernel

private theorem box17503_7_gram1208_run : box17503_7_gram1207_left.bind (run row17503Orientation.signs 11 0xa28591a4a98182a0a28591a4a98182a091a4a25151a8) = box17503_7_gram1208_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28591a4a98182a0a28591a4a98182a091a4a25151a8 box17503_7_gram1208_run0_eq (box17503_7_gram1208_run8_eq)

private def box17503_7_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1208_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1208_left : Option (Grid 11) := box17503_7_gram1208_leftRows.map Grid.ofRows
private theorem box17503_7_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1208_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1208_left := by decide +kernel

private def box17503_7_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1208_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1208_right : Option (Grid 11) := box17503_7_gram1208_rightRows.map Grid.ofRows
private theorem box17503_7_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1208_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1208_right := by decide +kernel

private def box17503_7_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1208_left.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1209_run0 : Option (Grid 11) := box17503_7_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1209_run0_eq : (box17503_7_gram1208_left.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a891849084908384a140a1a3819381a0818031)) = box17503_7_gram1209_run0 := by decide +kernel

private def box17503_7_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1209_run0.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a89184))).map Grid.toRows)
private def box17503_7_gram1209_run8 : Option (Grid 11) := box17503_7_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1209_run8_eq : (box17503_7_gram1209_run0.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a89184)) = box17503_7_gram1209_run8 := by decide +kernel

private def box17503_7_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1209_run8.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a19381))).map Grid.toRows)
private def box17503_7_gram1209_run16 : Option (Grid 11) := box17503_7_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1209_run16_eq : (box17503_7_gram1209_run8.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a19381)) = box17503_7_gram1209_run16 := by decide +kernel

private def box17503_7_gram1209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1209_run16.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a8))).map Grid.toRows)
private def box17503_7_gram1209_run24 : Option (Grid 11) := box17503_7_gram1209_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1209_run24_eq : (box17503_7_gram1209_run16.bind (run row17503Orientation.signs 8 0x953292a1a241a921952132402130a9204320321032a921a995a8)) = box17503_7_gram1209_run24 := by decide +kernel

private def box17503_7_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1209_run24.bind (run row17503Orientation.signs 5 0x953292a1a241a9219521))).map Grid.toRows)
private def box17503_7_gram1209_run32 : Option (Grid 11) := box17503_7_gram1209_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1209_run32_eq : (box17503_7_gram1209_run24.bind (run row17503Orientation.signs 5 0x953292a1a241a9219521)) = box17503_7_gram1209_run32 := by decide +kernel

private theorem box17503_7_gram1209_run : box17503_7_gram1208_left.bind (run row17503Orientation.signs 37 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a891849084908384a140a1a3819381a0818031) = box17503_7_gram1209_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a891849084908384a140a1a3819381a0818031 box17503_7_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a89184 box17503_7_gram1209_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a19381 box17503_7_gram1209_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x953292a1a241a921952132402130a9204320321032a921a995a8 box17503_7_gram1209_run24_eq (box17503_7_gram1209_run32_eq))))

def box17503_7_gram1209 : Tree 11 := .close 37 0x953292a1a241a921952132402130a9204320321032a921a995a893a84298a2859285a943954354a1938143819081408182a042a053a851a891849084908384a140a1a3819381a0818031
private theorem box17503_7_gram1209_checked : box17503_7_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1208_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1209_run (by decide +kernel)

private def box17503_7_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1208_right.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a053a891a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1210_run0 : Option (Grid 11) := box17503_7_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1210_run0_eq : (box17503_7_gram1208_right.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a053a891a850a884a1a3819381a0818031)) = box17503_7_gram1210_run0 := by decide +kernel

private def box17503_7_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1210_run0.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a0))).map Grid.toRows)
private def box17503_7_gram1210_run8 : Option (Grid 11) := box17503_7_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1210_run8_eq : (box17503_7_gram1210_run0.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a0)) = box17503_7_gram1210_run8 := by decide +kernel

private def box17503_7_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1210_run8.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a285))).map Grid.toRows)
private def box17503_7_gram1210_run16 : Option (Grid 11) := box17503_7_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1210_run16_eq : (box17503_7_gram1210_run8.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a993a8a285)) = box17503_7_gram1210_run16 := by decide +kernel

private theorem box17503_7_gram1210_run : box17503_7_gram1208_right.bind (run row17503Orientation.signs 24 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a053a891a850a884a1a3819381a0818031) = box17503_7_gram1210_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a053a891a850a884a1a3819381a0818031 box17503_7_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a0 box17503_7_gram1210_run8_eq (box17503_7_gram1210_run16_eq))

def box17503_7_gram1210 : Tree 11 := .close 24 0x8094905292a12130321032a993a8a28591a4a943954354a14381408182a021a053a891a850a884a1a3819381a0818031
private theorem box17503_7_gram1210_checked : box17503_7_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1208_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1210_run (by decide +kernel)

def box17503_7_gram1208 : Tree 11 := .split 11 0xa28591a4a98182a0a28591a4a98182a091a4a25151a8 1 8 (136258057965871) box17503_7_gram1209 box17503_7_gram1210
private theorem box17503_7_gram1208_checked : box17503_7_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1207_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1208_run box17503_7_gram1208_left_eq box17503_7_gram1208_right_eq box17503_7_gram1209_checked box17503_7_gram1210_checked

private def box17503_7_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1207_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a840a1a081))).map Grid.toRows)
private def box17503_7_gram1211_run0 : Option (Grid 11) := box17503_7_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1211_run0_eq : (box17503_7_gram1207_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a840a1a081)) = box17503_7_gram1211_run0 := by decide +kernel

private def box17503_7_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1211_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram1211_run8 : Option (Grid 11) := box17503_7_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1211_run8_eq : (box17503_7_gram1211_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram1211_run8 := by decide +kernel

private theorem box17503_7_gram1211_run : box17503_7_gram1207_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a251904151a840a1a081) = box17503_7_gram1211_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a251904151a840a1a081 box17503_7_gram1211_run0_eq (box17503_7_gram1211_run8_eq)

private def box17503_7_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1211_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1211_left : Option (Grid 11) := box17503_7_gram1211_leftRows.map Grid.ofRows
private theorem box17503_7_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1211_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1211_left := by decide +kernel

private def box17503_7_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1211_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1211_right : Option (Grid 11) := box17503_7_gram1211_rightRows.map Grid.ofRows
private theorem box17503_7_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1211_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1211_right := by decide +kernel

private def box17503_7_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1211_left.bind (run row17503Orientation.signs 8 0xa142213032a993a832a84298a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1212_run0 : Option (Grid 11) := box17503_7_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1212_run0_eq : (box17503_7_gram1211_left.bind (run row17503Orientation.signs 8 0xa142213032a993a832a84298a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031)) = box17503_7_gram1212_run0 := by decide +kernel

private def box17503_7_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1212_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a832a84298a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_7_gram1212_run8 : Option (Grid 11) := box17503_7_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1212_run8_eq : (box17503_7_gram1212_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a832a84298a2859285a943954354a1a98193814381)) = box17503_7_gram1212_run8 := by decide +kernel

private def box17503_7_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1212_run8.bind (run row17503Orientation.signs 6 0xa142213032a993a832a84298))).map Grid.toRows)
private def box17503_7_gram1212_run16 : Option (Grid 11) := box17503_7_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1212_run16_eq : (box17503_7_gram1212_run8.bind (run row17503Orientation.signs 6 0xa142213032a993a832a84298)) = box17503_7_gram1212_run16 := by decide +kernel

private theorem box17503_7_gram1212_run : box17503_7_gram1211_left.bind (run row17503Orientation.signs 22 0xa142213032a993a832a84298a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031) = box17503_7_gram1212_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa142213032a993a832a84298a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031 box17503_7_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa142213032a993a832a84298a2859285a943954354a1a98193814381 box17503_7_gram1212_run8_eq (box17503_7_gram1212_run16_eq))

def box17503_7_gram1212 : Tree 11 := .close 22 0xa142213032a993a832a84298a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031
private theorem box17503_7_gram1212_checked : box17503_7_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1211_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1212_run (by decide +kernel)

private def box17503_7_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1211_right.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1213_run0 : Option (Grid 11) := box17503_7_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1213_run0_eq : (box17503_7_gram1211_right.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a053a851a850a8918484a1a381a0818031)) = box17503_7_gram1213_run0 := by decide +kernel

private def box17503_7_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1213_run0.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a0))).map Grid.toRows)
private def box17503_7_gram1213_run8 : Option (Grid 11) := box17503_7_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1213_run8_eq : (box17503_7_gram1213_run0.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a0)) = box17503_7_gram1213_run8 := by decide +kernel

private def box17503_7_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1213_run8.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943))).map Grid.toRows)
private def box17503_7_gram1213_run16 : Option (Grid 11) := box17503_7_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1213_run16_eq : (box17503_7_gram1213_run8.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943)) = box17503_7_gram1213_run16 := by decide +kernel

private def box17503_7_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1213_run16.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240))).map Grid.toRows)
private def box17503_7_gram1213_run24 : Option (Grid 11) := box17503_7_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1213_run24_eq : (box17503_7_gram1213_run16.bind (run row17503Orientation.signs 8 0x904393a290a24392a0929052a93242a1a3213240)) = box17503_7_gram1213_run24 := by decide +kernel

private def box17503_7_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1213_run24.bind (run row17503Orientation.signs 2 0x904393a2))).map Grid.toRows)
private def box17503_7_gram1213_run32 : Option (Grid 11) := box17503_7_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1213_run32_eq : (box17503_7_gram1213_run24.bind (run row17503Orientation.signs 2 0x904393a2)) = box17503_7_gram1213_run32 := by decide +kernel

private theorem box17503_7_gram1213_run : box17503_7_gram1211_right.bind (run row17503Orientation.signs 34 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a053a851a850a8918484a1a381a0818031) = box17503_7_gram1213_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a053a851a850a8918484a1a381a0818031 box17503_7_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a0 box17503_7_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943 box17503_7_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x904393a290a24392a0929052a93242a1a3213240 box17503_7_gram1213_run24_eq (box17503_7_gram1213_run32_eq))))

def box17503_7_gram1213 : Tree 11 := .close 34 0x904393a290a24392a0929052a93242a1a3213240213032a993a890a84298a2859285a943954354a1a98193814381408182a042a053a851a850a8918484a1a381a0818031
private theorem box17503_7_gram1213_checked : box17503_7_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1211_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1213_run (by decide +kernel)

def box17503_7_gram1211 : Tree 11 := .split 9 0xa28582a0a28582a0a251904151a840a1a081 1 8 (136258057965871) box17503_7_gram1212 box17503_7_gram1213
private theorem box17503_7_gram1211_checked : box17503_7_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1207_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1211_run box17503_7_gram1211_left_eq box17503_7_gram1211_right_eq box17503_7_gram1212_checked box17503_7_gram1213_checked

def box17503_7_gram1207 : Tree 11 := .split 3 0x51a4a081a041 8 10 (-58271646482077) box17503_7_gram1208 box17503_7_gram1211
private theorem box17503_7_gram1207_checked : box17503_7_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1199_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1207_run box17503_7_gram1207_left_eq box17503_7_gram1207_right_eq box17503_7_gram1208_checked box17503_7_gram1211_checked

def box17503_7_gram1199 : Tree 11 := .split 1 0x8031 1 10 (159642561373885) box17503_7_gram1200 box17503_7_gram1207
private theorem box17503_7_gram1199_checked : box17503_7_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1199_run box17503_7_gram1199_left_eq box17503_7_gram1199_right_eq box17503_7_gram1200_checked box17503_7_gram1207_checked

def box17503_7_gram1195 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1196 box17503_7_gram1199
theorem box17503_7_gram1195_checked : box17503_7_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1169_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1195_run box17503_7_gram1195_left_eq box17503_7_gram1195_right_eq box17503_7_gram1196_checked box17503_7_gram1199_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

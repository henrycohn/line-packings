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
private theorem box17503_8_gram455_run : box17503_8_gram429_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram429_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram429_right

private def box17503_8_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram429_right 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram455_left : Option (Grid 11) := box17503_8_gram455_leftRows.map Grid.ofRows
private theorem box17503_8_gram455_left_eq : splitChild? row17503Orientation.signs box17503_8_gram429_right 0 0 1 8 (51238083071855) false = box17503_8_gram455_left := by decide +kernel

private def box17503_8_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram429_right 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram455_right : Option (Grid 11) := box17503_8_gram455_rightRows.map Grid.ofRows
private theorem box17503_8_gram455_right_eq : splitChild? row17503Orientation.signs box17503_8_gram429_right 0 0 1 8 (51238083071855) true = box17503_8_gram455_right := by decide +kernel

private def box17503_8_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram455_left.bind (run row17503Orientation.signs 2 0x43818731))).map Grid.toRows)
private def box17503_8_gram456_run0 : Option (Grid 11) := box17503_8_gram456_run0Rows.map Grid.ofRows
private theorem box17503_8_gram456_run0_eq : (box17503_8_gram455_left.bind (run row17503Orientation.signs 2 0x43818731)) = box17503_8_gram456_run0 := by decide +kernel

private theorem box17503_8_gram456_run : box17503_8_gram455_left.bind (run row17503Orientation.signs 2 0x43818731) = box17503_8_gram456_run0 :=
  box17503_8_gram456_run0_eq

private def box17503_8_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram456_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram456_left : Option (Grid 11) := box17503_8_gram456_leftRows.map Grid.ofRows
private theorem box17503_8_gram456_left_eq : splitChild? row17503Orientation.signs box17503_8_gram456_run0 0 0 1 10 (122349429750258) false = box17503_8_gram456_left := by decide +kernel

private def box17503_8_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram456_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram456_right : Option (Grid 11) := box17503_8_gram456_rightRows.map Grid.ofRows
private theorem box17503_8_gram456_right_eq : splitChild? row17503Orientation.signs box17503_8_gram456_run0 0 0 1 10 (122349429750258) true = box17503_8_gram456_right := by decide +kernel

private def box17503_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram456_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_8_gram457_run0 : Option (Grid 11) := box17503_8_gram457_run0Rows.map Grid.ofRows
private theorem box17503_8_gram457_run0_eq : (box17503_8_gram456_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_8_gram457_run0 := by decide +kernel

private theorem box17503_8_gram457_run : box17503_8_gram456_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_8_gram457_run0 :=
  box17503_8_gram457_run0_eq

def box17503_8_gram457 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_8_gram457_checked : box17503_8_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram456_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram457_run (by decide +kernel)

private def box17503_8_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram456_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081a0414031431043814031431084a14031))).map Grid.toRows)
private def box17503_8_gram458_run0 : Option (Grid 11) := box17503_8_gram458_run0Rows.map Grid.ofRows
private theorem box17503_8_gram458_run0_eq : (box17503_8_gram456_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081a0414031431043814031431084a14031)) = box17503_8_gram458_run0 := by decide +kernel

private def box17503_8_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram458_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081))).map Grid.toRows)
private def box17503_8_gram458_run8 : Option (Grid 11) := box17503_8_gram458_run8Rows.map Grid.ofRows
private theorem box17503_8_gram458_run8_eq : (box17503_8_gram458_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081)) = box17503_8_gram458_run8 := by decide +kernel

private def box17503_8_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram458_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a0821032106194))).map Grid.toRows)
private def box17503_8_gram458_run16 : Option (Grid 11) := box17503_8_gram458_run16Rows.map Grid.ofRows
private theorem box17503_8_gram458_run16_eq : (box17503_8_gram458_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a0821032106194)) = box17503_8_gram458_run16 := by decide +kernel

private def box17503_8_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram458_run16.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671))).map Grid.toRows)
private def box17503_8_gram458_run24 : Option (Grid 11) := box17503_8_gram458_run24Rows.map Grid.ofRows
private theorem box17503_8_gram458_run24_eq : (box17503_8_gram458_run16.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671)) = box17503_8_gram458_run24 := by decide +kernel

private def box17503_8_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram458_run24.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a0))).map Grid.toRows)
private def box17503_8_gram458_run32 : Option (Grid 11) := box17503_8_gram458_run32Rows.map Grid.ofRows
private theorem box17503_8_gram458_run32_eq : (box17503_8_gram458_run24.bind (run row17503Orientation.signs 8 0xa940a920a2859084906292a1403184a0)) = box17503_8_gram458_run32 := by decide +kernel

private theorem box17503_8_gram458_run : box17503_8_gram456_right.bind (run row17503Orientation.signs 40 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081a0414031431043814031431084a14031) = box17503_8_gram458_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081a0414031431043814031431084a14031 box17503_8_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081 box17503_8_gram458_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a0821032106194 box17503_8_gram458_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671 box17503_8_gram458_run24_eq (box17503_8_gram458_run32_eq))))

def box17503_8_gram458 : Tree 11 := .close 40 0xa940a920a2859084906292a1403184a082a0a98021304310a285918460848671904180418431403184a082103210619491844381804184a021a0431040a1a081a0414031431043814031431084a14031
private theorem box17503_8_gram458_checked : box17503_8_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram456_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram458_run (by decide +kernel)

def box17503_8_gram456 : Tree 11 := .split 2 0x43818731 1 10 (122349429750258) box17503_8_gram457 box17503_8_gram458
private theorem box17503_8_gram456_checked : box17503_8_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram456_run box17503_8_gram456_left_eq box17503_8_gram456_right_eq box17503_8_gram457_checked box17503_8_gram458_checked

private theorem box17503_8_gram459_run : box17503_8_gram455_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram455_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram455_right

private def box17503_8_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram455_right 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram459_left : Option (Grid 11) := box17503_8_gram459_leftRows.map Grid.ofRows
private theorem box17503_8_gram459_left_eq : splitChild? row17503Orientation.signs box17503_8_gram455_right 0 0 1 10 (122349429750258) false = box17503_8_gram459_left := by decide +kernel

private def box17503_8_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram455_right 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram459_right : Option (Grid 11) := box17503_8_gram459_rightRows.map Grid.ofRows
private theorem box17503_8_gram459_right_eq : splitChild? row17503Orientation.signs box17503_8_gram455_right 0 0 1 10 (122349429750258) true = box17503_8_gram459_right := by decide +kernel

private def box17503_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram459_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram460_run0 : Option (Grid 11) := box17503_8_gram460_run0Rows.map Grid.ofRows
private theorem box17503_8_gram460_run0_eq : (box17503_8_gram459_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram460_run0 := by decide +kernel

private theorem box17503_8_gram460_run : box17503_8_gram459_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram460_run0 :=
  box17503_8_gram460_run0_eq

private def box17503_8_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram460_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram460_left : Option (Grid 11) := box17503_8_gram460_leftRows.map Grid.ofRows
private theorem box17503_8_gram460_left_eq : splitChild? row17503Orientation.signs box17503_8_gram460_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram460_left := by decide +kernel

private def box17503_8_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram460_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram460_right : Option (Grid 11) := box17503_8_gram460_rightRows.map Grid.ofRows
private theorem box17503_8_gram460_right_eq : splitChild? row17503Orientation.signs box17503_8_gram460_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram460_right := by decide +kernel

private def box17503_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram460_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_8_gram461_run0 : Option (Grid 11) := box17503_8_gram461_run0Rows.map Grid.ofRows
private theorem box17503_8_gram461_run0_eq : (box17503_8_gram460_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1)) = box17503_8_gram461_run0 := by decide +kernel

private theorem box17503_8_gram461_run : box17503_8_gram460_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1) = box17503_8_gram461_run0 :=
  box17503_8_gram461_run0_eq

private def box17503_8_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram461_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram461_left : Option (Grid 11) := box17503_8_gram461_leftRows.map Grid.ofRows
private theorem box17503_8_gram461_left_eq : splitChild? row17503Orientation.signs box17503_8_gram461_run0 0 0 1 8 (75712822480597) false = box17503_8_gram461_left := by decide +kernel

private def box17503_8_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram461_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram461_right : Option (Grid 11) := box17503_8_gram461_rightRows.map Grid.ofRows
private theorem box17503_8_gram461_right_eq : splitChild? row17503Orientation.signs box17503_8_gram461_run0 0 0 1 8 (75712822480597) true = box17503_8_gram461_right := by decide +kernel

private def box17503_8_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram461_left.bind (run row17503Orientation.signs 8 0x82919281923182a0a28021808210321021a8a2859384918482a1438184a02180a0814081803184a0))).map Grid.toRows)
private def box17503_8_gram462_run0 : Option (Grid 11) := box17503_8_gram462_run0Rows.map Grid.ofRows
private theorem box17503_8_gram462_run0_eq : (box17503_8_gram461_left.bind (run row17503Orientation.signs 8 0x82919281923182a0a28021808210321021a8a2859384918482a1438184a02180a0814081803184a0)) = box17503_8_gram462_run0 := by decide +kernel

private def box17503_8_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram462_run0.bind (run row17503Orientation.signs 8 0x82919281923182a0a28021808210321021a8a28593849184))).map Grid.toRows)
private def box17503_8_gram462_run8 : Option (Grid 11) := box17503_8_gram462_run8Rows.map Grid.ofRows
private theorem box17503_8_gram462_run8_eq : (box17503_8_gram462_run0.bind (run row17503Orientation.signs 8 0x82919281923182a0a28021808210321021a8a28593849184)) = box17503_8_gram462_run8 := by decide +kernel

private def box17503_8_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram462_run8.bind (run row17503Orientation.signs 4 0x82919281923182a0))).map Grid.toRows)
private def box17503_8_gram462_run16 : Option (Grid 11) := box17503_8_gram462_run16Rows.map Grid.ofRows
private theorem box17503_8_gram462_run16_eq : (box17503_8_gram462_run8.bind (run row17503Orientation.signs 4 0x82919281923182a0)) = box17503_8_gram462_run16 := by decide +kernel

private theorem box17503_8_gram462_run : box17503_8_gram461_left.bind (run row17503Orientation.signs 20 0x82919281923182a0a28021808210321021a8a2859384918482a1438184a02180a0814081803184a0) = box17503_8_gram462_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82919281923182a0a28021808210321021a8a2859384918482a1438184a02180a0814081803184a0 box17503_8_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281923182a0a28021808210321021a8a28593849184 box17503_8_gram462_run8_eq (box17503_8_gram462_run16_eq))

def box17503_8_gram462 : Tree 11 := .close 20 0x82919281923182a0a28021808210321021a8a2859384918482a1438184a02180a0814081803184a0
private theorem box17503_8_gram462_checked : box17503_8_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram462_run (by decide +kernel)

private def box17503_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram461_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184408184a0218050a8a0814081803184a0))).map Grid.toRows)
private def box17503_8_gram463_run0 : Option (Grid 11) := box17503_8_gram463_run0Rows.map Grid.ofRows
private theorem box17503_8_gram463_run0_eq : (box17503_8_gram461_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184408184a0218050a8a0814081803184a0)) = box17503_8_gram463_run0 := by decide +kernel

private def box17503_8_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram463_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184))).map Grid.toRows)
private def box17503_8_gram463_run8 : Option (Grid 11) := box17503_8_gram463_run8Rows.map Grid.ofRows
private theorem box17503_8_gram463_run8_eq : (box17503_8_gram463_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184)) = box17503_8_gram463_run8 := by decide +kernel

private def box17503_8_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram463_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a491849084))).map Grid.toRows)
private def box17503_8_gram463_run16 : Option (Grid 11) := box17503_8_gram463_run16Rows.map Grid.ofRows
private theorem box17503_8_gram463_run16_eq : (box17503_8_gram463_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a491849084)) = box17503_8_gram463_run16 := by decide +kernel

private def box17503_8_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram463_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052))).map Grid.toRows)
private def box17503_8_gram463_run24 : Option (Grid 11) := box17503_8_gram463_run24Rows.map Grid.ofRows
private theorem box17503_8_gram463_run24_eq : (box17503_8_gram463_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a9212180a9408240a92042987296a28591849052)) = box17503_8_gram463_run24 := by decide +kernel

private def box17503_8_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram463_run24.bind (run row17503Orientation.signs 6 0x976297a192a172a1a9212180))).map Grid.toRows)
private def box17503_8_gram463_run32 : Option (Grid 11) := box17503_8_gram463_run32Rows.map Grid.ofRows
private theorem box17503_8_gram463_run32_eq : (box17503_8_gram463_run24.bind (run row17503Orientation.signs 6 0x976297a192a172a1a9212180)) = box17503_8_gram463_run32 := by decide +kernel

private theorem box17503_8_gram463_run : box17503_8_gram461_right.bind (run row17503Orientation.signs 38 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184408184a0218050a8a0814081803184a0) = box17503_8_gram463_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184408184a0218050a8a0814081803184a0 box17503_8_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184 box17503_8_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a491849084 box17503_8_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a1a9212180a9408240a92042987296a28591849052 box17503_8_gram463_run24_eq (box17503_8_gram463_run32_eq))))

def box17503_8_gram463 : Tree 11 := .close 38 0x976297a192a172a1a9212180a9408240a92042987296a28591849052928184a082a09580a28592a49184908482544081904184a0a980428042109184408184a0218050a8a0814081803184a0
private theorem box17503_8_gram463_checked : box17503_8_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram461_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram463_run (by decide +kernel)

def box17503_8_gram461 : Tree 11 := .split 8 0x408184a0a081a041408182a5a28584a1 1 8 (75712822480597) box17503_8_gram462 box17503_8_gram463
private theorem box17503_8_gram461_checked : box17503_8_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram461_run box17503_8_gram461_left_eq box17503_8_gram461_right_eq box17503_8_gram462_checked box17503_8_gram463_checked

private def box17503_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram460_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081))).map Grid.toRows)
private def box17503_8_gram464_run0 : Option (Grid 11) := box17503_8_gram464_run0Rows.map Grid.ofRows
private theorem box17503_8_gram464_run0_eq : (box17503_8_gram460_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081)) = box17503_8_gram464_run0 := by decide +kernel

private theorem box17503_8_gram464_run : box17503_8_gram460_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081) = box17503_8_gram464_run0 :=
  box17503_8_gram464_run0_eq

private def box17503_8_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram464_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram464_left : Option (Grid 11) := box17503_8_gram464_leftRows.map Grid.ofRows
private theorem box17503_8_gram464_left_eq : splitChild? row17503Orientation.signs box17503_8_gram464_run0 0 0 1 8 (75712822480597) false = box17503_8_gram464_left := by decide +kernel

private def box17503_8_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram464_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram464_right : Option (Grid 11) := box17503_8_gram464_rightRows.map Grid.ofRows
private theorem box17503_8_gram464_right_eq : splitChild? row17503Orientation.signs box17503_8_gram464_run0 0 0 1 8 (75712822480597) true = box17503_8_gram464_right := by decide +kernel

private def box17503_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram464_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_8_gram465_run0 : Option (Grid 11) := box17503_8_gram465_run0Rows.map Grid.ofRows
private theorem box17503_8_gram465_run0_eq : (box17503_8_gram464_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_8_gram465_run0 := by decide +kernel

private theorem box17503_8_gram465_run : box17503_8_gram464_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_8_gram465_run0 :=
  box17503_8_gram465_run0_eq

def box17503_8_gram465 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_8_gram465_checked : box17503_8_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram464_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram465_run (by decide +kernel)

private def box17503_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram464_right.bind (run row17503Orientation.signs 5 0x408184a0a08140818031))).map Grid.toRows)
private def box17503_8_gram466_run0 : Option (Grid 11) := box17503_8_gram466_run0Rows.map Grid.ofRows
private theorem box17503_8_gram466_run0_eq : (box17503_8_gram464_right.bind (run row17503Orientation.signs 5 0x408184a0a08140818031)) = box17503_8_gram466_run0 := by decide +kernel

private theorem box17503_8_gram466_run : box17503_8_gram464_right.bind (run row17503Orientation.signs 5 0x408184a0a08140818031) = box17503_8_gram466_run0 :=
  box17503_8_gram466_run0_eq

private def box17503_8_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram466_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram466_left : Option (Grid 11) := box17503_8_gram466_leftRows.map Grid.ofRows
private theorem box17503_8_gram466_left_eq : splitChild? row17503Orientation.signs box17503_8_gram466_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram466_left := by decide +kernel

private def box17503_8_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram466_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram466_right : Option (Grid 11) := box17503_8_gram466_rightRows.map Grid.ofRows
private theorem box17503_8_gram466_right_eq : splitChild? row17503Orientation.signs box17503_8_gram466_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram466_right := by decide +kernel

private def box17503_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram466_left.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a075a851a870a882a587a3a381408184a0))).map Grid.toRows)
private def box17503_8_gram467_run0 : Option (Grid 11) := box17503_8_gram467_run0Rows.map Grid.ofRows
private theorem box17503_8_gram467_run0_eq : (box17503_8_gram466_left.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a075a851a870a882a587a3a381408184a0)) = box17503_8_gram467_run0 := by decide +kernel

private def box17503_8_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram467_run0.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a0))).map Grid.toRows)
private def box17503_8_gram467_run8 : Option (Grid 11) := box17503_8_gram467_run8Rows.map Grid.ofRows
private theorem box17503_8_gram467_run8_eq : (box17503_8_gram467_run0.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a0)) = box17503_8_gram467_run8 := by decide +kernel

private def box17503_8_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram467_run8.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187))).map Grid.toRows)
private def box17503_8_gram467_run16 : Option (Grid 11) := box17503_8_gram467_run16Rows.map Grid.ofRows
private theorem box17503_8_gram467_run16_eq : (box17503_8_gram467_run8.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a980958021808270a2502150723070a850a85187)) = box17503_8_gram467_run16 := by decide +kernel

private def box17503_8_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram467_run16.bind (run row17503Orientation.signs 6 0x905292a1a28182a0a9809580))).map Grid.toRows)
private def box17503_8_gram467_run24 : Option (Grid 11) := box17503_8_gram467_run24Rows.map Grid.ofRows
private theorem box17503_8_gram467_run24_eq : (box17503_8_gram467_run16.bind (run row17503Orientation.signs 6 0x905292a1a28182a0a9809580)) = box17503_8_gram467_run24 := by decide +kernel

private theorem box17503_8_gram467_run : box17503_8_gram466_left.bind (run row17503Orientation.signs 30 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a075a851a870a882a587a3a381408184a0) = box17503_8_gram467_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a075a851a870a882a587a3a381408184a0 box17503_8_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a0 box17503_8_gram467_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a28182a0a980958021808270a2502150723070a850a85187 box17503_8_gram467_run16_eq (box17503_8_gram467_run24_eq)))

def box17503_8_gram467 : Tree 11 := .close 30 0x905292a1a28182a0a980958021808270a2502150723070a850a85187a0879184908450a287a175a1408184a075a851a870a882a587a3a381408184a0
private theorem box17503_8_gram467_checked : box17503_8_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram466_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram467_run (by decide +kernel)

private def box17503_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram466_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a8a387a08750a287a193819184908487a3a381a081408184a0))).map Grid.toRows)
private def box17503_8_gram468_run0 : Option (Grid 11) := box17503_8_gram468_run0Rows.map Grid.ofRows
private theorem box17503_8_gram468_run0_eq : (box17503_8_gram466_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a8a387a08750a287a193819184908487a3a381a081408184a0)) = box17503_8_gram468_run0 := by decide +kernel

private def box17503_8_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram468_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a8a387a08750a287a1))).map Grid.toRows)
private def box17503_8_gram468_run8 : Option (Grid 11) := box17503_8_gram468_run8Rows.map Grid.ofRows
private theorem box17503_8_gram468_run8_eq : (box17503_8_gram468_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a8a387a08750a287a1)) = box17503_8_gram468_run8 := by decide +kernel

private def box17503_8_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram468_run8.bind (run row17503Orientation.signs 3 0x9052923132a0))).map Grid.toRows)
private def box17503_8_gram468_run16 : Option (Grid 11) := box17503_8_gram468_run16Rows.map Grid.ofRows
private theorem box17503_8_gram468_run16_eq : (box17503_8_gram468_run8.bind (run row17503Orientation.signs 3 0x9052923132a0)) = box17503_8_gram468_run16 := by decide +kernel

private theorem box17503_8_gram468_run : box17503_8_gram466_right.bind (run row17503Orientation.signs 19 0x9052923132a021a09580a25050a8a387a08750a287a193819184908487a3a381a081408184a0) = box17503_8_gram468_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9052923132a021a09580a25050a8a387a08750a287a193819184908487a3a381a081408184a0 box17503_8_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9052923132a021a09580a25050a8a387a08750a287a1 box17503_8_gram468_run8_eq (box17503_8_gram468_run16_eq))

def box17503_8_gram468 : Tree 11 := .close 19 0x9052923132a021a09580a25050a8a387a08750a287a193819184908487a3a381a081408184a0
private theorem box17503_8_gram468_checked : box17503_8_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram466_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram468_run (by decide +kernel)

def box17503_8_gram466 : Tree 11 := .split 5 0x408184a0a08140818031 8 10 (-109726581454584) box17503_8_gram467 box17503_8_gram468
private theorem box17503_8_gram466_checked : box17503_8_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram464_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram466_run box17503_8_gram466_left_eq box17503_8_gram466_right_eq box17503_8_gram467_checked box17503_8_gram468_checked

def box17503_8_gram464 : Tree 11 := .split 4 0x9041408184a0a081 1 8 (75712822480597) box17503_8_gram465 box17503_8_gram466
private theorem box17503_8_gram464_checked : box17503_8_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram460_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram464_run box17503_8_gram464_left_eq box17503_8_gram464_right_eq box17503_8_gram465_checked box17503_8_gram466_checked

def box17503_8_gram460 : Tree 11 := .split 3 0xa041408184a1 8 10 (-122349429750259) box17503_8_gram461 box17503_8_gram464
private theorem box17503_8_gram460_checked : box17503_8_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram459_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram460_run box17503_8_gram460_left_eq box17503_8_gram460_right_eq box17503_8_gram461_checked box17503_8_gram464_checked

private def box17503_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram459_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_8_gram469_run0 : Option (Grid 11) := box17503_8_gram469_run0Rows.map Grid.ofRows
private theorem box17503_8_gram469_run0_eq : (box17503_8_gram459_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_8_gram469_run0 := by decide +kernel

private theorem box17503_8_gram469_run : box17503_8_gram459_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_8_gram469_run0 :=
  box17503_8_gram469_run0_eq

private def box17503_8_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram469_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram469_left : Option (Grid 11) := box17503_8_gram469_leftRows.map Grid.ofRows
private theorem box17503_8_gram469_left_eq : splitChild? row17503Orientation.signs box17503_8_gram469_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram469_left := by decide +kernel

private def box17503_8_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram469_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram469_right : Option (Grid 11) := box17503_8_gram469_rightRows.map Grid.ofRows
private theorem box17503_8_gram469_right_eq : splitChild? row17503Orientation.signs box17503_8_gram469_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram469_right := by decide +kernel

private def box17503_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram469_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_8_gram470_run0 : Option (Grid 11) := box17503_8_gram470_run0Rows.map Grid.ofRows
private theorem box17503_8_gram470_run0_eq : (box17503_8_gram469_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_8_gram470_run0 := by decide +kernel

private theorem box17503_8_gram470_run : box17503_8_gram469_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_8_gram470_run0 :=
  box17503_8_gram470_run0_eq

private def box17503_8_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram470_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram470_left : Option (Grid 11) := box17503_8_gram470_leftRows.map Grid.ofRows
private theorem box17503_8_gram470_left_eq : splitChild? row17503Orientation.signs box17503_8_gram470_run0 0 0 1 8 (75712822480597) false = box17503_8_gram470_left := by decide +kernel

private def box17503_8_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram470_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram470_right : Option (Grid 11) := box17503_8_gram470_rightRows.map Grid.ofRows
private theorem box17503_8_gram470_right_eq : splitChild? row17503Orientation.signs box17503_8_gram470_run0 0 0 1 8 (75712822480597) true = box17503_8_gram470_right := by decide +kernel

private def box17503_8_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram470_left.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a980958042804210918490814081904184a0218050a8a08140818031))).map Grid.toRows)
private def box17503_8_gram471_run0 : Option (Grid 11) := box17503_8_gram471_run0Rows.map Grid.ofRows
private theorem box17503_8_gram471_run0_eq : (box17503_8_gram470_left.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a980958042804210918490814081904184a0218050a8a08140818031)) = box17503_8_gram471_run0 := by decide +kernel

private def box17503_8_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram471_run0.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a98095804280421091849081))).map Grid.toRows)
private def box17503_8_gram471_run8 : Option (Grid 11) := box17503_8_gram471_run8Rows.map Grid.ofRows
private theorem box17503_8_gram471_run8_eq : (box17503_8_gram471_run0.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a98095804280421091849081)) = box17503_8_gram471_run8 := by decide +kernel

private def box17503_8_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram471_run8.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281))).map Grid.toRows)
private def box17503_8_gram471_run16 : Option (Grid 11) := box17503_8_gram471_run16Rows.map Grid.ofRows
private theorem box17503_8_gram471_run16_eq : (box17503_8_gram471_run8.bind (run row17503Orientation.signs 8 0xa852a2918291a2819281a92182a02180a940a2859184825490529281)) = box17503_8_gram471_run16 := by decide +kernel

private def box17503_8_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram471_run16.bind (run row17503Orientation.signs 6 0xa852a2918291a2819281a921))).map Grid.toRows)
private def box17503_8_gram471_run24 : Option (Grid 11) := box17503_8_gram471_run24Rows.map Grid.ofRows
private theorem box17503_8_gram471_run24_eq : (box17503_8_gram471_run16.bind (run row17503Orientation.signs 6 0xa852a2918291a2819281a921)) = box17503_8_gram471_run24 := by decide +kernel

private theorem box17503_8_gram471_run : box17503_8_gram470_left.bind (run row17503Orientation.signs 30 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a980958042804210918490814081904184a0218050a8a08140818031) = box17503_8_gram471_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a980958042804210918490814081904184a0218050a8a08140818031 box17503_8_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a98095804280421091849081 box17503_8_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a2918291a2819281a92182a02180a940a2859184825490529281 box17503_8_gram471_run16_eq (box17503_8_gram471_run24_eq)))

def box17503_8_gram471 : Tree 11 := .close 30 0xa852a2918291a2819281a92182a02180a940a2859184825490529281924184a0a980958042804210918490814081904184a0218050a8a08140818031
private theorem box17503_8_gram471_checked : box17503_8_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram470_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram471_run (by decide +kernel)

private def box17503_8_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram470_right.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a042103210a0814081a041218084a140818031))).map Grid.toRows)
private def box17503_8_gram472_run0 : Option (Grid 11) := box17503_8_gram472_run0Rows.map Grid.ofRows
private theorem box17503_8_gram472_run0_eq : (box17503_8_gram470_right.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a042103210a0814081a041218084a140818031)) = box17503_8_gram472_run0 := by decide +kernel

private def box17503_8_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram472_run0.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a04210))).map Grid.toRows)
private def box17503_8_gram472_run8 : Option (Grid 11) := box17503_8_gram472_run8Rows.map Grid.ofRows
private theorem box17503_8_gram472_run8_eq : (box17503_8_gram472_run0.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a04210)) = box17503_8_gram472_run8 := by decide +kernel

private def box17503_8_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram472_run8.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a285))).map Grid.toRows)
private def box17503_8_gram472_run16 : Option (Grid 11) := box17503_8_gram472_run16Rows.map Grid.ofRows
private theorem box17503_8_gram472_run16_eq : (box17503_8_gram472_run8.bind (run row17503Orientation.signs 8 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a285)) = box17503_8_gram472_run16 := by decide +kernel

private def box17503_8_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram472_run16.bind (run row17503Orientation.signs 6 0x809490a29062605292a1a941))).map Grid.toRows)
private def box17503_8_gram472_run24 : Option (Grid 11) := box17503_8_gram472_run24Rows.map Grid.ofRows
private theorem box17503_8_gram472_run24_eq : (box17503_8_gram472_run16.bind (run row17503Orientation.signs 6 0x809490a29062605292a1a941)) = box17503_8_gram472_run24 := by decide +kernel

private theorem box17503_8_gram472_run : box17503_8_gram470_right.bind (run row17503Orientation.signs 30 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a042103210a0814081a041218084a140818031) = box17503_8_gram472_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a042103210a0814081a041218084a140818031 box17503_8_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a04210 box17503_8_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a285 box17503_8_gram472_run16_eq (box17503_8_gram472_run24_eq)))

def box17503_8_gram472 : Tree 11 := .close 30 0x809490a29062605292a1a94150a891a2a0822180a28582a0a980a28582544280428140819041823184a042103210a0814081a041218084a140818031
private theorem box17503_8_gram472_checked : box17503_8_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram470_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram472_run (by decide +kernel)

def box17503_8_gram470 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (75712822480597) box17503_8_gram471 box17503_8_gram472
private theorem box17503_8_gram470_checked : box17503_8_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram469_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram470_run box17503_8_gram470_left_eq box17503_8_gram470_right_eq box17503_8_gram471_checked box17503_8_gram472_checked

private def box17503_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram469_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram473_run0 : Option (Grid 11) := box17503_8_gram473_run0Rows.map Grid.ofRows
private theorem box17503_8_gram473_run0_eq : (box17503_8_gram469_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram473_run0 := by decide +kernel

private theorem box17503_8_gram473_run : box17503_8_gram469_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram473_run0 :=
  box17503_8_gram473_run0_eq

private def box17503_8_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram473_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram473_left : Option (Grid 11) := box17503_8_gram473_leftRows.map Grid.ofRows
private theorem box17503_8_gram473_left_eq : splitChild? row17503Orientation.signs box17503_8_gram473_run0 0 0 1 8 (75712822480597) false = box17503_8_gram473_left := by decide +kernel

private def box17503_8_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram473_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram473_right : Option (Grid 11) := box17503_8_gram473_rightRows.map Grid.ofRows
private theorem box17503_8_gram473_right_eq : splitChild? row17503Orientation.signs box17503_8_gram473_run0 0 0 1 8 (75712822480597) true = box17503_8_gram473_right := by decide +kernel

private def box17503_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram473_left.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a25070a850a850a240a19781a08187318031))).map Grid.toRows)
private def box17503_8_gram474_run0 : Option (Grid 11) := box17503_8_gram474_run0Rows.map Grid.ofRows
private theorem box17503_8_gram474_run0_eq : (box17503_8_gram473_left.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a25070a850a850a240a19781a08187318031)) = box17503_8_gram474_run0 := by decide +kernel

private def box17503_8_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram474_run0.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a250))).map Grid.toRows)
private def box17503_8_gram474_run8 : Option (Grid 11) := box17503_8_gram474_run8Rows.map Grid.ofRows
private theorem box17503_8_gram474_run8_eq : (box17503_8_gram474_run0.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a250)) = box17503_8_gram474_run8 := by decide +kernel

private def box17503_8_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram474_run8.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184))).map Grid.toRows)
private def box17503_8_gram474_run16 : Option (Grid 11) := box17503_8_gram474_run16Rows.map Grid.ofRows
private theorem box17503_8_gram474_run16_eq : (box17503_8_gram474_run8.bind (run row17503Orientation.signs 8 0x90529281908192a082a021a09076a285928582a09580a2509184)) = box17503_8_gram474_run16 := by decide +kernel

private def box17503_8_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram474_run16.bind (run row17503Orientation.signs 5 0x90529281908192a082a0))).map Grid.toRows)
private def box17503_8_gram474_run24 : Option (Grid 11) := box17503_8_gram474_run24Rows.map Grid.ofRows
private theorem box17503_8_gram474_run24_eq : (box17503_8_gram474_run16.bind (run row17503Orientation.signs 5 0x90529281908192a082a0)) = box17503_8_gram474_run24 := by decide +kernel

private theorem box17503_8_gram474_run : box17503_8_gram473_left.bind (run row17503Orientation.signs 29 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a25070a850a850a240a19781a08187318031) = box17503_8_gram474_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a25070a850a850a240a19781a08187318031 box17503_8_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a250 box17503_8_gram474_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90529281908192a082a021a09076a285928582a09580a2509184 box17503_8_gram474_run16_eq (box17503_8_gram474_run24_eq)))

def box17503_8_gram474 : Tree 11 := .close 29 0x90529281908192a082a021a09076a285928582a09580a2509184908450a260524081904184a0a980a25070a850a850a240a19781a08187318031
private theorem box17503_8_gram474_checked : box17503_8_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram474_run (by decide +kernel)

private def box17503_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram473_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031))).map Grid.toRows)
private def box17503_8_gram475_run0 : Option (Grid 11) := box17503_8_gram475_run0Rows.map Grid.ofRows
private theorem box17503_8_gram475_run0_eq : (box17503_8_gram473_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031)) = box17503_8_gram475_run0 := by decide +kernel

private theorem box17503_8_gram475_run : box17503_8_gram473_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031) = box17503_8_gram475_run0 :=
  box17503_8_gram475_run0_eq

private def box17503_8_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram475_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram475_left : Option (Grid 11) := box17503_8_gram475_leftRows.map Grid.ofRows
private theorem box17503_8_gram475_left_eq : splitChild? row17503Orientation.signs box17503_8_gram475_run0 0 0 1 10 (134972278045933) false = box17503_8_gram475_left := by decide +kernel

private def box17503_8_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram475_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram475_right : Option (Grid 11) := box17503_8_gram475_rightRows.map Grid.ofRows
private theorem box17503_8_gram475_right_eq : splitChild? row17503Orientation.signs box17503_8_gram475_run0 0 0 1 10 (134972278045933) true = box17503_8_gram475_right := by decide +kernel

private def box17503_8_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram475_left.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408184a0958091849084408184a0408184a051a887a3a381a081))).map Grid.toRows)
private def box17503_8_gram476_run0 : Option (Grid 11) := box17503_8_gram476_run0Rows.map Grid.ofRows
private theorem box17503_8_gram476_run0_eq : (box17503_8_gram475_left.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408184a0958091849084408184a0408184a051a887a3a381a081)) = box17503_8_gram476_run0 := by decide +kernel

private def box17503_8_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram476_run0.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408184a0958091849084))).map Grid.toRows)
private def box17503_8_gram476_run8 : Option (Grid 11) := box17503_8_gram476_run8Rows.map Grid.ofRows
private theorem box17503_8_gram476_run8_eq : (box17503_8_gram476_run0.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408184a0958091849084)) = box17503_8_gram476_run8 := by decide +kernel

private def box17503_8_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram476_run8.bind (run row17503Orientation.signs 2 0x50a2a251))).map Grid.toRows)
private def box17503_8_gram476_run16 : Option (Grid 11) := box17503_8_gram476_run16Rows.map Grid.ofRows
private theorem box17503_8_gram476_run16_eq : (box17503_8_gram476_run8.bind (run row17503Orientation.signs 2 0x50a2a251)) = box17503_8_gram476_run16 := by decide +kernel

private theorem box17503_8_gram476_run : box17503_8_gram475_left.bind (run row17503Orientation.signs 18 0x50a2a251519891a4a981408184a0958091849084408184a0408184a051a887a3a381a081) = box17503_8_gram476_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x50a2a251519891a4a981408184a0958091849084408184a0408184a051a887a3a381a081 box17503_8_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x50a2a251519891a4a981408184a0958091849084 box17503_8_gram476_run8_eq (box17503_8_gram476_run16_eq))

private def box17503_8_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram476_run16 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram476_left : Option (Grid 11) := box17503_8_gram476_leftRows.map Grid.ofRows
private theorem box17503_8_gram476_left_eq : splitChild? row17503Orientation.signs box17503_8_gram476_run16 0 0 8 10 (-109726581454584) false = box17503_8_gram476_left := by decide +kernel

private def box17503_8_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram476_run16 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram476_right : Option (Grid 11) := box17503_8_gram476_rightRows.map Grid.ofRows
private theorem box17503_8_gram476_right_eq : splitChild? row17503Orientation.signs box17503_8_gram476_run16 0 0 8 10 (-109726581454584) true = box17503_8_gram476_right := by decide +kernel

private def box17503_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram476_left.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a850a8519882a59184718387a1408184a0))).map Grid.toRows)
private def box17503_8_gram477_run0 : Option (Grid 11) := box17503_8_gram477_run0Rows.map Grid.ofRows
private theorem box17503_8_gram477_run0_eq : (box17503_8_gram476_left.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a850a8519882a59184718387a1408184a0)) = box17503_8_gram477_run0 := by decide +kernel

private def box17503_8_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram477_run0.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a8))).map Grid.toRows)
private def box17503_8_gram477_run8 : Option (Grid 11) := box17503_8_gram477_run8Rows.map Grid.ofRows
private theorem box17503_8_gram477_run8_eq : (box17503_8_gram477_run0.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a8)) = box17503_8_gram477_run8 := by decide +kernel

private def box17503_8_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram477_run8.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a9819781))).map Grid.toRows)
private def box17503_8_gram477_run16 : Option (Grid 11) := box17503_8_gram477_run16Rows.map Grid.ofRows
private theorem box17503_8_gram477_run16_eq : (box17503_8_gram477_run8.bind (run row17503Orientation.signs 8 0x923193212180823021303210218772969276918492a1a9819781)) = box17503_8_gram477_run16 := by decide +kernel

private def box17503_8_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram477_run16.bind (run row17503Orientation.signs 5 0x92319321218082302130))).map Grid.toRows)
private def box17503_8_gram477_run24 : Option (Grid 11) := box17503_8_gram477_run24Rows.map Grid.ofRows
private theorem box17503_8_gram477_run24_eq : (box17503_8_gram477_run16.bind (run row17503Orientation.signs 5 0x92319321218082302130)) = box17503_8_gram477_run24 := by decide +kernel

private theorem box17503_8_gram477_run : box17503_8_gram476_left.bind (run row17503Orientation.signs 29 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a850a8519882a59184718387a1408184a0) = box17503_8_gram477_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a850a8519882a59184718387a1408184a0 box17503_8_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a8 box17503_8_gram477_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x923193212180823021303210218772969276918492a1a9819781 box17503_8_gram477_run16_eq (box17503_8_gram477_run24_eq)))

def box17503_8_gram477 : Tree 11 := .close 29 0x923193212180823021303210218772969276918492a1a98197819381a2517251873184a0215075a851a850a8519882a59184718387a1408184a0
private theorem box17503_8_gram477_checked : box17503_8_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram476_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram477_run (by decide +kernel)

private def box17503_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram476_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a850a89184908487a350a2a381a08184a0))).map Grid.toRows)
private def box17503_8_gram478_run0 : Option (Grid 11) := box17503_8_gram478_run0Rows.map Grid.ofRows
private theorem box17503_8_gram478_run0_eq : (box17503_8_gram476_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a850a89184908487a350a2a381a08184a0)) = box17503_8_gram478_run0 := by decide +kernel

private def box17503_8_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram478_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a8))).map Grid.toRows)
private def box17503_8_gram478_run8 : Option (Grid 11) := box17503_8_gram478_run8Rows.map Grid.ofRows
private theorem box17503_8_gram478_run8_eq : (box17503_8_gram478_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a8)) = box17503_8_gram478_run8 := by decide +kernel

private def box17503_8_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram478_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a1))).map Grid.toRows)
private def box17503_8_gram478_run16 : Option (Grid 11) := box17503_8_gram478_run16Rows.map Grid.ofRows
private theorem box17503_8_gram478_run16_eq : (box17503_8_gram478_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285728597a1)) = box17503_8_gram478_run16 := by decide +kernel

private def box17503_8_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram478_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram478_run24 : Option (Grid 11) := box17503_8_gram478_run24Rows.map Grid.ofRows
private theorem box17503_8_gram478_run24_eq : (box17503_8_gram478_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram478_run24 := by decide +kernel

private theorem box17503_8_gram478_run : box17503_8_gram476_right.bind (run row17503Orientation.signs 25 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a850a89184908487a350a2a381a08184a0) = box17503_8_gram478_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a850a89184908487a350a2a381a08184a0 box17503_8_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a8 box17503_8_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a72197a28772969276a2859285728597a1 box17503_8_gram478_run16_eq (box17503_8_gram478_run24_eq)))

def box17503_8_gram478 : Tree 11 := .close 25 0x21a72197a28772969276a2859285728597a187a175a1a981978182a09580a25075a850a89184908487a350a2a381a08184a0
private theorem box17503_8_gram478_checked : box17503_8_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram476_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram478_run (by decide +kernel)

def box17503_8_gram476 : Tree 11 := .split 18 0x50a2a251519891a4a981408184a0958091849084408184a0408184a051a887a3a381a081 8 10 (-109726581454584) box17503_8_gram477 box17503_8_gram478
private theorem box17503_8_gram476_checked : box17503_8_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram475_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram476_run box17503_8_gram476_left_eq box17503_8_gram476_right_eq box17503_8_gram477_checked box17503_8_gram478_checked

private def box17503_8_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram475_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram479_run0 : Option (Grid 11) := box17503_8_gram479_run0Rows.map Grid.ofRows
private theorem box17503_8_gram479_run0_eq : (box17503_8_gram475_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram479_run0 := by decide +kernel

private theorem box17503_8_gram479_run : box17503_8_gram475_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram479_run0 :=
  box17503_8_gram479_run0_eq

private def box17503_8_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram479_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram479_left : Option (Grid 11) := box17503_8_gram479_leftRows.map Grid.ofRows
private theorem box17503_8_gram479_left_eq : splitChild? row17503Orientation.signs box17503_8_gram479_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram479_left := by decide +kernel

private def box17503_8_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram479_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram479_right : Option (Grid 11) := box17503_8_gram479_rightRows.map Grid.ofRows
private theorem box17503_8_gram479_right_eq : splitChild? row17503Orientation.signs box17503_8_gram479_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram479_right := by decide +kernel

private def box17503_8_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram479_left.bind (run row17503Orientation.signs 8 0x9184605284a050a882a5a285408184a0))).map Grid.toRows)
private def box17503_8_gram480_run0 : Option (Grid 11) := box17503_8_gram480_run0Rows.map Grid.ofRows
private theorem box17503_8_gram480_run0_eq : (box17503_8_gram479_left.bind (run row17503Orientation.signs 8 0x9184605284a050a882a5a285408184a0)) = box17503_8_gram480_run0 := by decide +kernel

private theorem box17503_8_gram480_run : box17503_8_gram479_left.bind (run row17503Orientation.signs 8 0x9184605284a050a882a5a285408184a0) = box17503_8_gram480_run0 :=
  box17503_8_gram480_run0_eq

private def box17503_8_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram480_run0 0 0 1 8 (87950192184968) false).map Grid.toRows)
private def box17503_8_gram480_left : Option (Grid 11) := box17503_8_gram480_leftRows.map Grid.ofRows
private theorem box17503_8_gram480_left_eq : splitChild? row17503Orientation.signs box17503_8_gram480_run0 0 0 1 8 (87950192184968) false = box17503_8_gram480_left := by decide +kernel

private def box17503_8_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram480_run0 0 0 1 8 (87950192184968) true).map Grid.toRows)
private def box17503_8_gram480_right : Option (Grid 11) := box17503_8_gram480_rightRows.map Grid.ofRows
private theorem box17503_8_gram480_right_eq : splitChild? row17503Orientation.signs box17503_8_gram480_run0 0 0 1 8 (87950192184968) true = box17503_8_gram480_right := by decide +kernel

private def box17503_8_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram480_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a095802180a250215051a8908450a2a081))).map Grid.toRows)
private def box17503_8_gram481_run0 : Option (Grid 11) := box17503_8_gram481_run0Rows.map Grid.ofRows
private theorem box17503_8_gram481_run0_eq : (box17503_8_gram480_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a095802180a250215051a8908450a2a081)) = box17503_8_gram481_run0 := by decide +kernel

private def box17503_8_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram481_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a2819081a25182a0))).map Grid.toRows)
private def box17503_8_gram481_run8 : Option (Grid 11) := box17503_8_gram481_run8Rows.map Grid.ofRows
private theorem box17503_8_gram481_run8_eq : (box17503_8_gram481_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a2819081a25182a0)) = box17503_8_gram481_run8 := by decide +kernel

private theorem box17503_8_gram481_run : box17503_8_gram480_left.bind (run row17503Orientation.signs 15 0x905292a1a981a2819081a25182a095802180a250215051a8908450a2a081) = box17503_8_gram481_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a1a981a2819081a25182a095802180a250215051a8908450a2a081 box17503_8_gram481_run0_eq (box17503_8_gram481_run8_eq)

def box17503_8_gram481 : Tree 11 := .close 15 0x905292a1a981a2819081a25182a095802180a250215051a8908450a2a081
private theorem box17503_8_gram481_checked : box17503_8_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram480_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram481_run (by decide +kernel)

private def box17503_8_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram480_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a190814081a25184a0958064802180215051a891849084a98140818031))).map Grid.toRows)
private def box17503_8_gram482_run0 : Option (Grid 11) := box17503_8_gram482_run0Rows.map Grid.ofRows
private theorem box17503_8_gram482_run0_eq : (box17503_8_gram480_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a190814081a25184a0958064802180215051a891849084a98140818031)) = box17503_8_gram482_run0 := by decide +kernel

private def box17503_8_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram482_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a190814081a25184a095806480))).map Grid.toRows)
private def box17503_8_gram482_run8 : Option (Grid 11) := box17503_8_gram482_run8Rows.map Grid.ofRows
private theorem box17503_8_gram482_run8_eq : (box17503_8_gram482_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a190814081a25184a095806480)) = box17503_8_gram482_run8 := by decide +kernel

private def box17503_8_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram482_run8.bind (run row17503Orientation.signs 4 0x8064869260929052))).map Grid.toRows)
private def box17503_8_gram482_run16 : Option (Grid 11) := box17503_8_gram482_run16Rows.map Grid.ofRows
private theorem box17503_8_gram482_run16_eq : (box17503_8_gram482_run8.bind (run row17503Orientation.signs 4 0x8064869260929052)) = box17503_8_gram482_run16 := by decide +kernel

private theorem box17503_8_gram482_run : box17503_8_gram480_right.bind (run row17503Orientation.signs 20 0x806486926092905292a182a190814081a25184a0958064802180215051a891849084a98140818031) = box17503_8_gram482_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x806486926092905292a182a190814081a25184a0958064802180215051a891849084a98140818031 box17503_8_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x806486926092905292a182a190814081a25184a095806480 box17503_8_gram482_run8_eq (box17503_8_gram482_run16_eq))

def box17503_8_gram482 : Tree 11 := .close 20 0x806486926092905292a182a190814081a25184a0958064802180215051a891849084a98140818031
private theorem box17503_8_gram482_checked : box17503_8_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram480_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram482_run (by decide +kernel)

def box17503_8_gram480 : Tree 11 := .split 8 0x9184605284a050a882a5a285408184a0 1 8 (87950192184968) box17503_8_gram481 box17503_8_gram482
private theorem box17503_8_gram480_checked : box17503_8_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram479_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram480_run box17503_8_gram480_left_eq box17503_8_gram480_right_eq box17503_8_gram481_checked box17503_8_gram482_checked

private def box17503_8_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram479_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0215051a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_8_gram483_run0 : Option (Grid 11) := box17503_8_gram483_run0Rows.map Grid.ofRows
private theorem box17503_8_gram483_run0_eq : (box17503_8_gram479_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0215051a850a887a3a381a081408184a0)) = box17503_8_gram483_run0 := by decide +kernel

private def box17503_8_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram483_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0))).map Grid.toRows)
private def box17503_8_gram483_run8 : Option (Grid 11) := box17503_8_gram483_run8Rows.map Grid.ofRows
private theorem box17503_8_gram483_run8_eq : (box17503_8_gram483_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0)) = box17503_8_gram483_run8 := by decide +kernel

private def box17503_8_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram483_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781))).map Grid.toRows)
private def box17503_8_gram483_run16 : Option (Grid 11) := box17503_8_gram483_run16Rows.map Grid.ofRows
private theorem box17503_8_gram483_run16_eq : (box17503_8_gram483_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2857285a9819781)) = box17503_8_gram483_run16 := by decide +kernel

private theorem box17503_8_gram483_run : box17503_8_gram479_right.bind (run row17503Orientation.signs 24 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0215051a850a887a3a381a081408184a0) = box17503_8_gram483_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0215051a850a887a3a381a081408184a0 box17503_8_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0 box17503_8_gram483_run8_eq (box17503_8_gram483_run16_eq))

def box17503_8_gram483 : Tree 11 := .close 24 0x312032a921a99276a2857285a9819781938182a075a89184718387a1a25184a0215051a850a887a3a381a081408184a0
private theorem box17503_8_gram483_checked : box17503_8_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram479_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram483_run (by decide +kernel)

def box17503_8_gram479 : Tree 11 := .split 1 0xa041 8 10 (-109726581454584) box17503_8_gram480 box17503_8_gram483
private theorem box17503_8_gram479_checked : box17503_8_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram475_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram479_run box17503_8_gram479_left_eq box17503_8_gram479_right_eq box17503_8_gram480_checked box17503_8_gram483_checked

def box17503_8_gram475 : Tree 11 := .split 5 0x904151a050a8a0818031 1 10 (134972278045933) box17503_8_gram476 box17503_8_gram479
private theorem box17503_8_gram475_checked : box17503_8_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram473_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram475_run box17503_8_gram475_left_eq box17503_8_gram475_right_eq box17503_8_gram476_checked box17503_8_gram479_checked

def box17503_8_gram473 : Tree 11 := .split 3 0xa041408184a1 1 8 (75712822480597) box17503_8_gram474 box17503_8_gram475
private theorem box17503_8_gram473_checked : box17503_8_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram469_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram473_run box17503_8_gram473_left_eq box17503_8_gram473_right_eq box17503_8_gram474_checked box17503_8_gram475_checked

def box17503_8_gram469 : Tree 11 := .split 1 0x91a4 8 10 (-122349429750259) box17503_8_gram470 box17503_8_gram473
private theorem box17503_8_gram469_checked : box17503_8_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram459_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram469_run box17503_8_gram469_left_eq box17503_8_gram469_right_eq box17503_8_gram470_checked box17503_8_gram473_checked

def box17503_8_gram459 : Tree 11 := .split 0 0x0 1 10 (122349429750258) box17503_8_gram460 box17503_8_gram469
private theorem box17503_8_gram459_checked : box17503_8_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram459_run box17503_8_gram459_left_eq box17503_8_gram459_right_eq box17503_8_gram460_checked box17503_8_gram469_checked

def box17503_8_gram455 : Tree 11 := .split 0 0x0 1 8 (51238083071855) box17503_8_gram456 box17503_8_gram459
theorem box17503_8_gram455_checked : box17503_8_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram455_run box17503_8_gram455_left_eq box17503_8_gram455_right_eq box17503_8_gram456_checked box17503_8_gram459_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

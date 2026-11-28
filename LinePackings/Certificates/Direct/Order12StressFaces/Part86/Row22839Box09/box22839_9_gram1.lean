module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.Bounds

/-! # Gram checks for row 22839 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram0_left.bind (run row22839Orientation.signs 4 0x2130321021539541))).map Grid.toRows)
private def box22839_9_gram1_run0 : Option (Grid 12) := box22839_9_gram1_run0Rows.map Grid.ofRows
private theorem box22839_9_gram1_run0_eq : (box22839_9_gram0_left.bind (run row22839Orientation.signs 4 0x2130321021539541)) = box22839_9_gram1_run0 := by decide +kernel

private theorem box22839_9_gram1_run : box22839_9_gram0_left.bind (run row22839Orientation.signs 4 0x2130321021539541) = box22839_9_gram1_run0 :=
  box22839_9_gram1_run0_eq

private def box22839_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram1_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box22839_9_gram1_left : Option (Grid 12) := box22839_9_gram1_leftRows.map Grid.ofRows
private theorem box22839_9_gram1_left_eq : splitChild? row22839Orientation.signs box22839_9_gram1_run0 0 0 4 5 (72287998934570) false = box22839_9_gram1_left := by decide +kernel

private def box22839_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram1_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box22839_9_gram1_right : Option (Grid 12) := box22839_9_gram1_rightRows.map Grid.ofRows
private theorem box22839_9_gram1_right_eq : splitChild? row22839Orientation.signs box22839_9_gram1_run0 0 0 4 5 (72287998934570) true = box22839_9_gram1_right := by decide +kernel

private def box22839_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_9_gram2_run0 : Option (Grid 12) := box22839_9_gram2_run0Rows.map Grid.ofRows
private theorem box22839_9_gram2_run0_eq : (box22839_9_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_9_gram2_run0 := by decide +kernel

private theorem box22839_9_gram2_run : box22839_9_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_9_gram2_run0 :=
  box22839_9_gram2_run0_eq

private def box22839_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram2_run0 0 0 0 5 (166794288464647) false).map Grid.toRows)
private def box22839_9_gram2_left : Option (Grid 12) := box22839_9_gram2_leftRows.map Grid.ofRows
private theorem box22839_9_gram2_left_eq : splitChild? row22839Orientation.signs box22839_9_gram2_run0 0 0 0 5 (166794288464647) false = box22839_9_gram2_left := by decide +kernel

private def box22839_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram2_run0 0 0 0 5 (166794288464647) true).map Grid.toRows)
private def box22839_9_gram2_right : Option (Grid 12) := box22839_9_gram2_rightRows.map Grid.ofRows
private theorem box22839_9_gram2_right_eq : splitChild? row22839Orientation.signs box22839_9_gram2_run0 0 0 0 5 (166794288464647) true = box22839_9_gram2_right := by decide +kernel

private def box22839_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram2_left.bind (run row22839Orientation.signs 4 0x5410406540516540))).map Grid.toRows)
private def box22839_9_gram3_run0 : Option (Grid 12) := box22839_9_gram3_run0Rows.map Grid.ofRows
private theorem box22839_9_gram3_run0_eq : (box22839_9_gram2_left.bind (run row22839Orientation.signs 4 0x5410406540516540)) = box22839_9_gram3_run0 := by decide +kernel

private theorem box22839_9_gram3_run : box22839_9_gram2_left.bind (run row22839Orientation.signs 4 0x5410406540516540) = box22839_9_gram3_run0 :=
  box22839_9_gram3_run0_eq

def box22839_9_gram3 : Tree 12 := .close 4 0x5410406540516540
private theorem box22839_9_gram3_checked : box22839_9_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram3_run (by decide +kernel)

private theorem box22839_9_gram4_run : box22839_9_gram2_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram2_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram2_right

private def box22839_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram2_right 0 0 4 5 (49931447443333) false).map Grid.toRows)
private def box22839_9_gram4_left : Option (Grid 12) := box22839_9_gram4_leftRows.map Grid.ofRows
private theorem box22839_9_gram4_left_eq : splitChild? row22839Orientation.signs box22839_9_gram2_right 0 0 4 5 (49931447443333) false = box22839_9_gram4_left := by decide +kernel

private def box22839_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram2_right 0 0 4 5 (49931447443333) true).map Grid.toRows)
private def box22839_9_gram4_right : Option (Grid 12) := box22839_9_gram4_rightRows.map Grid.ofRows
private theorem box22839_9_gram4_right_eq : splitChild? row22839Orientation.signs box22839_9_gram2_right 0 0 4 5 (49931447443333) true = box22839_9_gram4_right := by decide +kernel

private def box22839_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_9_gram5_run0 : Option (Grid 12) := box22839_9_gram5_run0Rows.map Grid.ofRows
private theorem box22839_9_gram5_run0_eq : (box22839_9_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_9_gram5_run0 := by decide +kernel

private theorem box22839_9_gram5_run : box22839_9_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_9_gram5_run0 :=
  box22839_9_gram5_run0_eq

def box22839_9_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_9_gram5_checked : box22839_9_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram5_run (by decide +kernel)

private theorem box22839_9_gram6_run : box22839_9_gram4_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram4_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram4_right

private def box22839_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram4_right 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22839_9_gram6_left : Option (Grid 12) := box22839_9_gram6_leftRows.map Grid.ofRows
private theorem box22839_9_gram6_left_eq : splitChild? row22839Orientation.signs box22839_9_gram4_right 0 0 0 5 (187138265336244) false = box22839_9_gram6_left := by decide +kernel

private def box22839_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram4_right 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22839_9_gram6_right : Option (Grid 12) := box22839_9_gram6_rightRows.map Grid.ofRows
private theorem box22839_9_gram6_right_eq : splitChild? row22839Orientation.signs box22839_9_gram4_right 0 0 0 5 (187138265336244) true = box22839_9_gram6_right := by decide +kernel

private def box22839_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram6_left.bind (run row22839Orientation.signs 12 0x54bab465a574753264906540321060527351215065405310))).map Grid.toRows)
private def box22839_9_gram7_run0 : Option (Grid 12) := box22839_9_gram7_run0Rows.map Grid.ofRows
private theorem box22839_9_gram7_run0_eq : (box22839_9_gram6_left.bind (run row22839Orientation.signs 12 0x54bab465a574753264906540321060527351215065405310)) = box22839_9_gram7_run0 := by decide +kernel

private theorem box22839_9_gram7_run : box22839_9_gram6_left.bind (run row22839Orientation.signs 12 0x54bab465a574753264906540321060527351215065405310) = box22839_9_gram7_run0 :=
  box22839_9_gram7_run0_eq

def box22839_9_gram7 : Tree 12 := .close 12 0x54bab465a574753264906540321060527351215065405310
private theorem box22839_9_gram7_checked : box22839_9_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram7_run (by decide +kernel)

private def box22839_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram6_right.bind (run row22839Orientation.signs 19 0xb465b26575326490654032102153605264906540403164903210605243514051215065405310))).map Grid.toRows)
private def box22839_9_gram8_run0 : Option (Grid 12) := box22839_9_gram8_run0Rows.map Grid.ofRows
private theorem box22839_9_gram8_run0_eq : (box22839_9_gram6_right.bind (run row22839Orientation.signs 19 0xb465b26575326490654032102153605264906540403164903210605243514051215065405310)) = box22839_9_gram8_run0 := by decide +kernel

private theorem box22839_9_gram8_run : box22839_9_gram6_right.bind (run row22839Orientation.signs 19 0xb465b26575326490654032102153605264906540403164903210605243514051215065405310) = box22839_9_gram8_run0 :=
  box22839_9_gram8_run0_eq

private def box22839_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram8_run0 0 0 4 5 (61109723188951) false).map Grid.toRows)
private def box22839_9_gram8_left : Option (Grid 12) := box22839_9_gram8_leftRows.map Grid.ofRows
private theorem box22839_9_gram8_left_eq : splitChild? row22839Orientation.signs box22839_9_gram8_run0 0 0 4 5 (61109723188951) false = box22839_9_gram8_left := by decide +kernel

private def box22839_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram8_run0 0 0 4 5 (61109723188951) true).map Grid.toRows)
private def box22839_9_gram8_right : Option (Grid 12) := box22839_9_gram8_rightRows.map Grid.ofRows
private theorem box22839_9_gram8_right_eq : splitChild? row22839Orientation.signs box22839_9_gram8_run0 0 0 4 5 (61109723188951) true = box22839_9_gram8_right := by decide +kernel

private def box22839_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram8_left.bind (run row22839Orientation.signs 5 0x54bab465a574a5416540))).map Grid.toRows)
private def box22839_9_gram9_run0 : Option (Grid 12) := box22839_9_gram9_run0Rows.map Grid.ofRows
private theorem box22839_9_gram9_run0_eq : (box22839_9_gram8_left.bind (run row22839Orientation.signs 5 0x54bab465a574a5416540)) = box22839_9_gram9_run0 := by decide +kernel

private theorem box22839_9_gram9_run : box22839_9_gram8_left.bind (run row22839Orientation.signs 5 0x54bab465a574a5416540) = box22839_9_gram9_run0 :=
  box22839_9_gram9_run0_eq

def box22839_9_gram9 : Tree 12 := .close 5 0x54bab465a574a5416540
private theorem box22839_9_gram9_checked : box22839_9_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram9_run (by decide +kernel)

private def box22839_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram8_right.bind (run row22839Orientation.signs 8 0x54baa5747532b4607354b054b0624051))).map Grid.toRows)
private def box22839_9_gram10_run0 : Option (Grid 12) := box22839_9_gram10_run0Rows.map Grid.ofRows
private theorem box22839_9_gram10_run0_eq : (box22839_9_gram8_right.bind (run row22839Orientation.signs 8 0x54baa5747532b4607354b054b0624051)) = box22839_9_gram10_run0 := by decide +kernel

private theorem box22839_9_gram10_run : box22839_9_gram8_right.bind (run row22839Orientation.signs 8 0x54baa5747532b4607354b054b0624051) = box22839_9_gram10_run0 :=
  box22839_9_gram10_run0_eq

def box22839_9_gram10 : Tree 12 := .close 8 0x54baa5747532b4607354b054b0624051
private theorem box22839_9_gram10_checked : box22839_9_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram10_run (by decide +kernel)

def box22839_9_gram8 : Tree 12 := .split 19 0xb465b26575326490654032102153605264906540403164903210605243514051215065405310 4 5 (61109723188951) box22839_9_gram9 box22839_9_gram10
private theorem box22839_9_gram8_checked : box22839_9_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram8_run box22839_9_gram8_left_eq box22839_9_gram8_right_eq box22839_9_gram9_checked box22839_9_gram10_checked

def box22839_9_gram6 : Tree 12 := .split 0 0x0 0 5 (187138265336244) box22839_9_gram7 box22839_9_gram8
private theorem box22839_9_gram6_checked : box22839_9_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram6_run box22839_9_gram6_left_eq box22839_9_gram6_right_eq box22839_9_gram7_checked box22839_9_gram8_checked

def box22839_9_gram4 : Tree 12 := .split 0 0x0 4 5 (49931447443333) box22839_9_gram5 box22839_9_gram6
private theorem box22839_9_gram4_checked : box22839_9_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram4_run box22839_9_gram4_left_eq box22839_9_gram4_right_eq box22839_9_gram5_checked box22839_9_gram6_checked

def box22839_9_gram2 : Tree 12 := .split 2 0xa7434351 0 5 (166794288464647) box22839_9_gram3 box22839_9_gram4
private theorem box22839_9_gram2_checked : box22839_9_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram2_run box22839_9_gram2_left_eq box22839_9_gram2_right_eq box22839_9_gram3_checked box22839_9_gram4_checked

private theorem box22839_9_gram11_run : box22839_9_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram1_right

private def box22839_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram1_right 0 0 0 5 (166794288464647) false).map Grid.toRows)
private def box22839_9_gram11_left : Option (Grid 12) := box22839_9_gram11_leftRows.map Grid.ofRows
private theorem box22839_9_gram11_left_eq : splitChild? row22839Orientation.signs box22839_9_gram1_right 0 0 0 5 (166794288464647) false = box22839_9_gram11_left := by decide +kernel

private def box22839_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram1_right 0 0 0 5 (166794288464647) true).map Grid.toRows)
private def box22839_9_gram11_right : Option (Grid 12) := box22839_9_gram11_rightRows.map Grid.ofRows
private theorem box22839_9_gram11_right_eq : splitChild? row22839Orientation.signs box22839_9_gram1_right 0 0 0 5 (166794288464647) true = box22839_9_gram11_right := by decide +kernel

private def box22839_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram11_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674857376427532735185314231649042606540213053203210a587a74375327351435140515021649021508530213053103210605240515021213032104375805121506540))).map Grid.toRows)
private def box22839_9_gram12_run0 : Option (Grid 12) := box22839_9_gram12_run0Rows.map Grid.ofRows
private theorem box22839_9_gram12_run0_eq : (box22839_9_gram11_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674857376427532735185314231649042606540213053203210a587a74375327351435140515021649021508530213053103210605240515021213032104375805121506540)) = box22839_9_gram12_run0 := by decide +kernel

private def box22839_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram12_run0.bind (run row22839Orientation.signs 7 0x65baa587a5b6a6b5a67485737642))).map Grid.toRows)
private def box22839_9_gram12_run32 : Option (Grid 12) := box22839_9_gram12_run32Rows.map Grid.ofRows
private theorem box22839_9_gram12_run32_eq : (box22839_9_gram12_run0.bind (run row22839Orientation.signs 7 0x65baa587a5b6a6b5a67485737642)) = box22839_9_gram12_run32 := by decide +kernel

private theorem box22839_9_gram12_run : box22839_9_gram11_left.bind (run row22839Orientation.signs 39 0x65baa587a5b6a6b5a674857376427532735185314231649042606540213053203210a587a74375327351435140515021649021508530213053103210605240515021213032104375805121506540) = box22839_9_gram12_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x65baa587a5b6a6b5a674857376427532735185314231649042606540213053203210a587a74375327351435140515021649021508530213053103210605240515021213032104375805121506540 box22839_9_gram12_run0_eq (box22839_9_gram12_run32_eq)

def box22839_9_gram12 : Tree 12 := .close 39 0x65baa587a5b6a6b5a674857376427532735185314231649042606540213053203210a587a74375327351435140515021649021508530213053103210605240515021213032104375805121506540
private theorem box22839_9_gram12_checked : box22839_9_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram12_run (by decide +kernel)

private theorem box22839_9_gram13_run : box22839_9_gram11_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram11_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram11_right

private def box22839_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram11_right 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box22839_9_gram13_left : Option (Grid 12) := box22839_9_gram13_leftRows.map Grid.ofRows
private theorem box22839_9_gram13_left_eq : splitChild? row22839Orientation.signs box22839_9_gram11_right 0 0 4 5 (94644550425807) false = box22839_9_gram13_left := by decide +kernel

private def box22839_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram11_right 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box22839_9_gram13_right : Option (Grid 12) := box22839_9_gram13_rightRows.map Grid.ofRows
private theorem box22839_9_gram13_right_eq : splitChild? row22839Orientation.signs box22839_9_gram11_right 0 0 4 5 (94644550425807) true = box22839_9_gram13_right := by decide +kernel

private def box22839_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051))).map Grid.toRows)
private def box22839_9_gram14_run0 : Option (Grid 12) := box22839_9_gram14_run0Rows.map Grid.ofRows
private theorem box22839_9_gram14_run0_eq : (box22839_9_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051)) = box22839_9_gram14_run0 := by decide +kernel

private theorem box22839_9_gram14_run : box22839_9_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051) = box22839_9_gram14_run0 :=
  box22839_9_gram14_run0_eq

private def box22839_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram14_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22839_9_gram14_left : Option (Grid 12) := box22839_9_gram14_leftRows.map Grid.ofRows
private theorem box22839_9_gram14_left_eq : splitChild? row22839Orientation.signs box22839_9_gram14_run0 0 0 0 5 (187138265336244) false = box22839_9_gram14_left := by decide +kernel

private def box22839_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram14_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22839_9_gram14_right : Option (Grid 12) := box22839_9_gram14_rightRows.map Grid.ofRows
private theorem box22839_9_gram14_right_eq : splitChild? row22839Orientation.signs box22839_9_gram14_run0 0 0 0 5 (187138265336244) true = box22839_9_gram14_right := by decide +kernel

private def box22839_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram14_left.bind (run row22839Orientation.signs 32 0x54baa5747532b460321054bab05440516490b46054bab065a574b05460527532b460654021303210b054b062649021303210b265605273514051215065405310))).map Grid.toRows)
private def box22839_9_gram15_run0 : Option (Grid 12) := box22839_9_gram15_run0Rows.map Grid.ofRows
private theorem box22839_9_gram15_run0_eq : (box22839_9_gram14_left.bind (run row22839Orientation.signs 32 0x54baa5747532b460321054bab05440516490b46054bab065a574b05460527532b460654021303210b054b062649021303210b265605273514051215065405310)) = box22839_9_gram15_run0 := by decide +kernel

private theorem box22839_9_gram15_run : box22839_9_gram14_left.bind (run row22839Orientation.signs 32 0x54baa5747532b460321054bab05440516490b46054bab065a574b05460527532b460654021303210b054b062649021303210b265605273514051215065405310) = box22839_9_gram15_run0 :=
  box22839_9_gram15_run0_eq

def box22839_9_gram15 : Tree 12 := .close 32 0x54baa5747532b460321054bab05440516490b46054bab065a574b05460527532b460654021303210b054b062649021303210b265605273514051215065405310
private theorem box22839_9_gram15_checked : box22839_9_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram15_run (by decide +kernel)

private def box22839_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310))).map Grid.toRows)
private def box22839_9_gram16_run0 : Option (Grid 12) := box22839_9_gram16_run0Rows.map Grid.ofRows
private theorem box22839_9_gram16_run0_eq : (box22839_9_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310)) = box22839_9_gram16_run0 := by decide +kernel

private theorem box22839_9_gram16_run : box22839_9_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310) = box22839_9_gram16_run0 :=
  box22839_9_gram16_run0_eq

private def box22839_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram16_run0 0 0 4 5 (83466274680188) false).map Grid.toRows)
private def box22839_9_gram16_left : Option (Grid 12) := box22839_9_gram16_leftRows.map Grid.ofRows
private theorem box22839_9_gram16_left_eq : splitChild? row22839Orientation.signs box22839_9_gram16_run0 0 0 4 5 (83466274680188) false = box22839_9_gram16_left := by decide +kernel

private def box22839_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram16_run0 0 0 4 5 (83466274680188) true).map Grid.toRows)
private def box22839_9_gram16_right : Option (Grid 12) := box22839_9_gram16_rightRows.map Grid.ofRows
private theorem box22839_9_gram16_right_eq : splitChild? row22839Orientation.signs box22839_9_gram16_run0 0 0 4 5 (83466274680188) true = box22839_9_gram16_right := by decide +kernel

private def box22839_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram16_left.bind (run row22839Orientation.signs 9 0x54bab460b054b062b4a5b265a57440516540))).map Grid.toRows)
private def box22839_9_gram17_run0 : Option (Grid 12) := box22839_9_gram17_run0Rows.map Grid.ofRows
private theorem box22839_9_gram17_run0_eq : (box22839_9_gram16_left.bind (run row22839Orientation.signs 9 0x54bab460b054b062b4a5b265a57440516540)) = box22839_9_gram17_run0 := by decide +kernel

private theorem box22839_9_gram17_run : box22839_9_gram16_left.bind (run row22839Orientation.signs 9 0x54bab460b054b062b4a5b265a57440516540) = box22839_9_gram17_run0 :=
  box22839_9_gram17_run0_eq

def box22839_9_gram17 : Tree 12 := .close 9 0x54bab460b054b062b4a5b265a57440516540
private theorem box22839_9_gram17_checked : box22839_9_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram17_run (by decide +kernel)

private def box22839_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram16_right.bind (run row22839Orientation.signs 13 0x60526490654060526490654060526540a0546490a574a0434051))).map Grid.toRows)
private def box22839_9_gram18_run0 : Option (Grid 12) := box22839_9_gram18_run0Rows.map Grid.ofRows
private theorem box22839_9_gram18_run0_eq : (box22839_9_gram16_right.bind (run row22839Orientation.signs 13 0x60526490654060526490654060526540a0546490a574a0434051)) = box22839_9_gram18_run0 := by decide +kernel

private theorem box22839_9_gram18_run : box22839_9_gram16_right.bind (run row22839Orientation.signs 13 0x60526490654060526490654060526540a0546490a574a0434051) = box22839_9_gram18_run0 :=
  box22839_9_gram18_run0_eq

private def box22839_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram18_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram18_left : Option (Grid 12) := box22839_9_gram18_leftRows.map Grid.ofRows
private theorem box22839_9_gram18_left_eq : splitChild? row22839Orientation.signs box22839_9_gram18_run0 0 0 0 5 (197310253772042) false = box22839_9_gram18_left := by decide +kernel

private def box22839_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram18_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram18_right : Option (Grid 12) := box22839_9_gram18_rightRows.map Grid.ofRows
private theorem box22839_9_gram18_right_eq : splitChild? row22839Orientation.signs box22839_9_gram18_run0 0 0 0 5 (197310253772042) true = box22839_9_gram18_right := by decide +kernel

private def box22839_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram18_left.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a6406540a5b6a6b5a57460527532735140513250a64065405310))).map Grid.toRows)
private def box22839_9_gram19_run0 : Option (Grid 12) := box22839_9_gram19_run0Rows.map Grid.ofRows
private theorem box22839_9_gram19_run0_eq : (box22839_9_gram18_left.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a6406540a5b6a6b5a57460527532735140513250a64065405310)) = box22839_9_gram19_run0 := by decide +kernel

private theorem box22839_9_gram19_run : box22839_9_gram18_left.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a6406540a5b6a6b5a57460527532735140513250a64065405310) = box22839_9_gram19_run0 :=
  box22839_9_gram19_run0_eq

def box22839_9_gram19 : Tree 12 := .close 16 0x65baa5b6a6b5a6406540a5b6a6b5a57460527532735140513250a64065405310
private theorem box22839_9_gram19_checked : box22839_9_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram19_run (by decide +kernel)

private def box22839_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram18_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5b465a574753264906540321065baa5b6a6b5a5742153605275326490a64065403210a5b6a6b5a574a0542153a04360527532405132502150a64065405310))).map Grid.toRows)
private def box22839_9_gram20_run0 : Option (Grid 12) := box22839_9_gram20_run0Rows.map Grid.ofRows
private theorem box22839_9_gram20_run0_eq : (box22839_9_gram18_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5b465a574753264906540321065baa5b6a6b5a5742153605275326490a64065403210a5b6a6b5a574a0542153a04360527532405132502150a64065405310)) = box22839_9_gram20_run0 := by decide +kernel

private def box22839_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram20_run0.bind (run row22839Orientation.signs 1 0xa4b5))).map Grid.toRows)
private def box22839_9_gram20_run32 : Option (Grid 12) := box22839_9_gram20_run32Rows.map Grid.ofRows
private theorem box22839_9_gram20_run32_eq : (box22839_9_gram20_run0.bind (run row22839Orientation.signs 1 0xa4b5)) = box22839_9_gram20_run32 := by decide +kernel

private theorem box22839_9_gram20_run : box22839_9_gram18_right.bind (run row22839Orientation.signs 33 0xa4b5b4a5b465a574753264906540321065baa5b6a6b5a5742153605275326490a64065403210a5b6a6b5a574a0542153a04360527532405132502150a64065405310) = box22839_9_gram20_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0xa4b5b4a5b465a574753264906540321065baa5b6a6b5a5742153605275326490a64065403210a5b6a6b5a574a0542153a04360527532405132502150a64065405310 box22839_9_gram20_run0_eq (box22839_9_gram20_run32_eq)

def box22839_9_gram20 : Tree 12 := .close 33 0xa4b5b4a5b465a574753264906540321065baa5b6a6b5a5742153605275326490a64065403210a5b6a6b5a574a0542153a04360527532405132502150a64065405310
private theorem box22839_9_gram20_checked : box22839_9_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram20_run (by decide +kernel)

def box22839_9_gram18 : Tree 12 := .split 13 0x60526490654060526490654060526540a0546490a574a0434051 0 5 (197310253772042) box22839_9_gram19 box22839_9_gram20
private theorem box22839_9_gram18_checked : box22839_9_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram18_run box22839_9_gram18_left_eq box22839_9_gram18_right_eq box22839_9_gram19_checked box22839_9_gram20_checked

def box22839_9_gram16 : Tree 12 := .split 8 0x75323210215332102153405121505310 4 5 (83466274680188) box22839_9_gram17 box22839_9_gram18
private theorem box22839_9_gram16_checked : box22839_9_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram16_run box22839_9_gram16_left_eq box22839_9_gram16_right_eq box22839_9_gram17_checked box22839_9_gram18_checked

def box22839_9_gram14 : Tree 12 := .split 3 0xa74343514051 0 5 (187138265336244) box22839_9_gram15 box22839_9_gram16
private theorem box22839_9_gram14_checked : box22839_9_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram14_run box22839_9_gram14_left_eq box22839_9_gram14_right_eq box22839_9_gram15_checked box22839_9_gram16_checked

private def box22839_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram13_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_9_gram21_run0 : Option (Grid 12) := box22839_9_gram21_run0Rows.map Grid.ofRows
private theorem box22839_9_gram21_run0_eq : (box22839_9_gram13_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_9_gram21_run0 := by decide +kernel

private theorem box22839_9_gram21_run : box22839_9_gram13_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_9_gram21_run0 :=
  box22839_9_gram21_run0_eq

private def box22839_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram21_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22839_9_gram21_left : Option (Grid 12) := box22839_9_gram21_leftRows.map Grid.ofRows
private theorem box22839_9_gram21_left_eq : splitChild? row22839Orientation.signs box22839_9_gram21_run0 0 0 0 5 (187138265336244) false = box22839_9_gram21_left := by decide +kernel

private def box22839_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram21_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22839_9_gram21_right : Option (Grid 12) := box22839_9_gram21_rightRows.map Grid.ofRows
private theorem box22839_9_gram21_right_eq : splitChild? row22839Orientation.signs box22839_9_gram21_run0 0 0 0 5 (187138265336244) true = box22839_9_gram21_right := by decide +kernel

private def box22839_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram21_left.bind (run row22839Orientation.signs 32 0xa574b05475326490b4603210b054b0626052b460654021303210b265b0626490654021303210a587b265a7436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_9_gram22_run0 : Option (Grid 12) := box22839_9_gram22_run0Rows.map Grid.ofRows
private theorem box22839_9_gram22_run0_eq : (box22839_9_gram21_left.bind (run row22839Orientation.signs 32 0xa574b05475326490b4603210b054b0626052b460654021303210b265b0626490654021303210a587b265a7436052753273514351405185313250215065405310)) = box22839_9_gram22_run0 := by decide +kernel

private theorem box22839_9_gram22_run : box22839_9_gram21_left.bind (run row22839Orientation.signs 32 0xa574b05475326490b4603210b054b0626052b460654021303210b265b0626490654021303210a587b265a7436052753273514351405185313250215065405310) = box22839_9_gram22_run0 :=
  box22839_9_gram22_run0_eq

private def box22839_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram22_run0 0 0 4 5 (105822826171425) false).map Grid.toRows)
private def box22839_9_gram22_left : Option (Grid 12) := box22839_9_gram22_leftRows.map Grid.ofRows
private theorem box22839_9_gram22_left_eq : splitChild? row22839Orientation.signs box22839_9_gram22_run0 0 0 4 5 (105822826171425) false = box22839_9_gram22_left := by decide +kernel

private def box22839_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram22_run0 0 0 4 5 (105822826171425) true).map Grid.toRows)
private def box22839_9_gram22_right : Option (Grid 12) := box22839_9_gram22_rightRows.map Grid.ofRows
private theorem box22839_9_gram22_right_eq : splitChild? row22839Orientation.signs box22839_9_gram22_run0 0 0 4 5 (105822826171425) true = box22839_9_gram22_right := by decide +kernel

private def box22839_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram22_left.bind (run row22839Orientation.signs 11 0x54bab460a574a754b054a743605243514051b4606540))).map Grid.toRows)
private def box22839_9_gram23_run0 : Option (Grid 12) := box22839_9_gram23_run0Rows.map Grid.ofRows
private theorem box22839_9_gram23_run0_eq : (box22839_9_gram22_left.bind (run row22839Orientation.signs 11 0x54bab460a574a754b054a743605243514051b4606540)) = box22839_9_gram23_run0 := by decide +kernel

private theorem box22839_9_gram23_run : box22839_9_gram22_left.bind (run row22839Orientation.signs 11 0x54bab460a574a754b054a743605243514051b4606540) = box22839_9_gram23_run0 :=
  box22839_9_gram23_run0_eq

def box22839_9_gram23 : Tree 12 := .close 11 0x54bab460a574a754b054a743605243514051b4606540
private theorem box22839_9_gram23_checked : box22839_9_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram23_run (by decide +kernel)

private def box22839_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram22_right.bind (run row22839Orientation.signs 23 0xb8a4b854854184bab4a88475b8a4b854854184bab854b46084bab895b0549853b960b46095408475b0544051b460))).map Grid.toRows)
private def box22839_9_gram24_run0 : Option (Grid 12) := box22839_9_gram24_run0Rows.map Grid.ofRows
private theorem box22839_9_gram24_run0_eq : (box22839_9_gram22_right.bind (run row22839Orientation.signs 23 0xb8a4b854854184bab4a88475b8a4b854854184bab854b46084bab895b0549853b960b46095408475b0544051b460)) = box22839_9_gram24_run0 := by decide +kernel

private theorem box22839_9_gram24_run : box22839_9_gram22_right.bind (run row22839Orientation.signs 23 0xb8a4b854854184bab4a88475b8a4b854854184bab854b46084bab895b0549853b960b46095408475b0544051b460) = box22839_9_gram24_run0 :=
  box22839_9_gram24_run0_eq

def box22839_9_gram24 : Tree 12 := .close 23 0xb8a4b854854184bab4a88475b8a4b854854184bab854b46084bab895b0549853b960b46095408475b0544051b460
private theorem box22839_9_gram24_checked : box22839_9_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram24_run (by decide +kernel)

def box22839_9_gram22 : Tree 12 := .split 32 0xa574b05475326490b4603210b054b0626052b460654021303210b265b0626490654021303210a587b265a7436052753273514351405185313250215065405310 4 5 (105822826171425) box22839_9_gram23 box22839_9_gram24
private theorem box22839_9_gram22_checked : box22839_9_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram22_run box22839_9_gram22_left_eq box22839_9_gram22_right_eq box22839_9_gram23_checked box22839_9_gram24_checked

private def box22839_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram21_right.bind (run row22839Orientation.signs 5 0x75323210215321505310))).map Grid.toRows)
private def box22839_9_gram25_run0 : Option (Grid 12) := box22839_9_gram25_run0Rows.map Grid.ofRows
private theorem box22839_9_gram25_run0_eq : (box22839_9_gram21_right.bind (run row22839Orientation.signs 5 0x75323210215321505310)) = box22839_9_gram25_run0 := by decide +kernel

private theorem box22839_9_gram25_run : box22839_9_gram21_right.bind (run row22839Orientation.signs 5 0x75323210215321505310) = box22839_9_gram25_run0 :=
  box22839_9_gram25_run0_eq

private def box22839_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram25_run0 0 0 4 5 (105822826171425) false).map Grid.toRows)
private def box22839_9_gram25_left : Option (Grid 12) := box22839_9_gram25_leftRows.map Grid.ofRows
private theorem box22839_9_gram25_left_eq : splitChild? row22839Orientation.signs box22839_9_gram25_run0 0 0 4 5 (105822826171425) false = box22839_9_gram25_left := by decide +kernel

private def box22839_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram25_run0 0 0 4 5 (105822826171425) true).map Grid.toRows)
private def box22839_9_gram25_right : Option (Grid 12) := box22839_9_gram25_rightRows.map Grid.ofRows
private theorem box22839_9_gram25_right_eq : splitChild? row22839Orientation.signs box22839_9_gram25_run0 0 0 4 5 (105822826171425) true = box22839_9_gram25_right := by decide +kernel

private def box22839_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram25_left.bind (run row22839Orientation.signs 6 0xa58785717154a74343514051))).map Grid.toRows)
private def box22839_9_gram26_run0 : Option (Grid 12) := box22839_9_gram26_run0Rows.map Grid.ofRows
private theorem box22839_9_gram26_run0_eq : (box22839_9_gram25_left.bind (run row22839Orientation.signs 6 0xa58785717154a74343514051)) = box22839_9_gram26_run0 := by decide +kernel

private theorem box22839_9_gram26_run : box22839_9_gram25_left.bind (run row22839Orientation.signs 6 0xa58785717154a74343514051) = box22839_9_gram26_run0 :=
  box22839_9_gram26_run0_eq

private def box22839_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram26_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram26_left : Option (Grid 12) := box22839_9_gram26_leftRows.map Grid.ofRows
private theorem box22839_9_gram26_left_eq : splitChild? row22839Orientation.signs box22839_9_gram26_run0 0 0 0 5 (197310253772042) false = box22839_9_gram26_left := by decide +kernel

private def box22839_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram26_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram26_right : Option (Grid 12) := box22839_9_gram26_rightRows.map Grid.ofRows
private theorem box22839_9_gram26_right_eq : splitChild? row22839Orientation.signs box22839_9_gram26_run0 0 0 0 5 (197310253772042) true = box22839_9_gram26_right := by decide +kernel

private def box22839_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram26_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5a574b460a640b054a054b06275326490b4603210b265a574a743a043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_9_gram27_run0 : Option (Grid 12) := box22839_9_gram27_run0Rows.map Grid.ofRows
private theorem box22839_9_gram27_run0_eq : (box22839_9_gram26_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5a574b460a640b054a054b06275326490b4603210b265a574a743a043605275327351435140513250215065405310)) = box22839_9_gram27_run0 := by decide +kernel

private theorem box22839_9_gram27_run : box22839_9_gram26_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5a574b460a640b054a054b06275326490b4603210b265a574a743a043605275327351435140513250215065405310) = box22839_9_gram27_run0 :=
  box22839_9_gram27_run0_eq

def box22839_9_gram27 : Tree 12 := .close 26 0x54baa5b6a6b5a574b460a640b054a054b06275326490b4603210b265a574a743a043605275327351435140513250215065405310
private theorem box22839_9_gram27_checked : box22839_9_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram27_run (by decide +kernel)

private def box22839_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram26_right.bind (run row22839Orientation.signs 16 0x4253605275326540321021536490321021536052435140513250215065405310))).map Grid.toRows)
private def box22839_9_gram28_run0 : Option (Grid 12) := box22839_9_gram28_run0Rows.map Grid.ofRows
private theorem box22839_9_gram28_run0_eq : (box22839_9_gram26_right.bind (run row22839Orientation.signs 16 0x4253605275326540321021536490321021536052435140513250215065405310)) = box22839_9_gram28_run0 := by decide +kernel

private theorem box22839_9_gram28_run : box22839_9_gram26_right.bind (run row22839Orientation.signs 16 0x4253605275326540321021536490321021536052435140513250215065405310) = box22839_9_gram28_run0 :=
  box22839_9_gram28_run0_eq

private def box22839_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram28_run0 0 0 4 5 (100233688298616) false).map Grid.toRows)
private def box22839_9_gram28_left : Option (Grid 12) := box22839_9_gram28_leftRows.map Grid.ofRows
private theorem box22839_9_gram28_left_eq : splitChild? row22839Orientation.signs box22839_9_gram28_run0 0 0 4 5 (100233688298616) false = box22839_9_gram28_left := by decide +kernel

private def box22839_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram28_run0 0 0 4 5 (100233688298616) true).map Grid.toRows)
private def box22839_9_gram28_right : Option (Grid 12) := box22839_9_gram28_rightRows.map Grid.ofRows
private theorem box22839_9_gram28_right_eq : splitChild? row22839Orientation.signs box22839_9_gram28_run0 0 0 4 5 (100233688298616) true = box22839_9_gram28_right := by decide +kernel

private def box22839_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram28_left.bind (run row22839Orientation.signs 30 0xa5b6a6b5a640654065baa5b6a6b5a674a574a754a0546052764264906540a5b6a6b5a674a5744253a743a04390436052764243514051649042506540))).map Grid.toRows)
private def box22839_9_gram29_run0 : Option (Grid 12) := box22839_9_gram29_run0Rows.map Grid.ofRows
private theorem box22839_9_gram29_run0_eq : (box22839_9_gram28_left.bind (run row22839Orientation.signs 30 0xa5b6a6b5a640654065baa5b6a6b5a674a574a754a0546052764264906540a5b6a6b5a674a5744253a743a04390436052764243514051649042506540)) = box22839_9_gram29_run0 := by decide +kernel

private theorem box22839_9_gram29_run : box22839_9_gram28_left.bind (run row22839Orientation.signs 30 0xa5b6a6b5a640654065baa5b6a6b5a674a574a754a0546052764264906540a5b6a6b5a674a5744253a743a04390436052764243514051649042506540) = box22839_9_gram29_run0 :=
  box22839_9_gram29_run0_eq

def box22839_9_gram29 : Tree 12 := .close 30 0xa5b6a6b5a640654065baa5b6a6b5a674a574a754a0546052764264906540a5b6a6b5a674a5744253a743a04390436052764243514051649042506540
private theorem box22839_9_gram29_checked : box22839_9_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram29_run (by decide +kernel)

private def box22839_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram28_right.bind (run row22839Orientation.signs 32 0x5394956464909560645065baa5b6a6b56052a640654065baa5b6a6b5a574a754a5b6a6b560526490a6406540a054605264906540a574a7436052a5326540a240a274a354735442539543a0436052435140516540))).map Grid.toRows)
private def box22839_9_gram30_run0 : Option (Grid 12) := box22839_9_gram30_run0Rows.map Grid.ofRows
private theorem box22839_9_gram30_run0_eq : (box22839_9_gram28_right.bind (run row22839Orientation.signs 32 0x5394956464909560645065baa5b6a6b56052a640654065baa5b6a6b5a574a754a5b6a6b560526490a6406540a054605264906540a574a7436052a5326540a240a274a354735442539543a0436052435140516540)) = box22839_9_gram30_run0 := by decide +kernel

private def box22839_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram30_run0.bind (run row22839Orientation.signs 10 0x5394956464909560645065baa5b6a6b56052a640))).map Grid.toRows)
private def box22839_9_gram30_run32 : Option (Grid 12) := box22839_9_gram30_run32Rows.map Grid.ofRows
private theorem box22839_9_gram30_run32_eq : (box22839_9_gram30_run0.bind (run row22839Orientation.signs 10 0x5394956464909560645065baa5b6a6b56052a640)) = box22839_9_gram30_run32 := by decide +kernel

private theorem box22839_9_gram30_run : box22839_9_gram28_right.bind (run row22839Orientation.signs 42 0x5394956464909560645065baa5b6a6b56052a640654065baa5b6a6b5a574a754a5b6a6b560526490a6406540a054605264906540a574a7436052a5326540a240a274a354735442539543a0436052435140516540) = box22839_9_gram30_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x5394956464909560645065baa5b6a6b56052a640654065baa5b6a6b5a574a754a5b6a6b560526490a6406540a054605264906540a574a7436052a5326540a240a274a354735442539543a0436052435140516540 box22839_9_gram30_run0_eq (box22839_9_gram30_run32_eq)

def box22839_9_gram30 : Tree 12 := .close 42 0x5394956464909560645065baa5b6a6b56052a640654065baa5b6a6b5a574a754a5b6a6b560526490a6406540a054605264906540a574a7436052a5326540a240a274a354735442539543a0436052435140516540
private theorem box22839_9_gram30_checked : box22839_9_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram30_run (by decide +kernel)

def box22839_9_gram28 : Tree 12 := .split 16 0x4253605275326540321021536490321021536052435140513250215065405310 4 5 (100233688298616) box22839_9_gram29 box22839_9_gram30
private theorem box22839_9_gram28_checked : box22839_9_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram28_run box22839_9_gram28_left_eq box22839_9_gram28_right_eq box22839_9_gram29_checked box22839_9_gram30_checked

def box22839_9_gram26 : Tree 12 := .split 6 0xa58785717154a74343514051 0 5 (197310253772042) box22839_9_gram27 box22839_9_gram28
private theorem box22839_9_gram26_checked : box22839_9_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram26_run box22839_9_gram26_left_eq box22839_9_gram26_right_eq box22839_9_gram27_checked box22839_9_gram28_checked

private theorem box22839_9_gram31_run : box22839_9_gram25_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram25_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram25_right

private def box22839_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram25_right 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram31_left : Option (Grid 12) := box22839_9_gram31_leftRows.map Grid.ofRows
private theorem box22839_9_gram31_left_eq : splitChild? row22839Orientation.signs box22839_9_gram25_right 0 0 0 5 (197310253772042) false = box22839_9_gram31_left := by decide +kernel

private def box22839_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram25_right 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram31_right : Option (Grid 12) := box22839_9_gram31_rightRows.map Grid.ofRows
private theorem box22839_9_gram31_right_eq : splitChild? row22839Orientation.signs box22839_9_gram25_right 0 0 0 5 (197310253772042) true = box22839_9_gram31_right := by decide +kernel

private def box22839_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram31_left.bind (run row22839Orientation.signs 32 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b095b054b0626490b460b2659853b06260526540b9a68475b2656052649095406540605275324051853165405310))).map Grid.toRows)
private def box22839_9_gram32_run0 : Option (Grid 12) := box22839_9_gram32_run0Rows.map Grid.ofRows
private theorem box22839_9_gram32_run0_eq : (box22839_9_gram31_left.bind (run row22839Orientation.signs 32 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b095b054b0626490b460b2659853b06260526540b9a68475b2656052649095406540605275324051853165405310)) = box22839_9_gram32_run0 := by decide +kernel

private def box22839_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram32_run0.bind (run row22839Orientation.signs 13 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574))).map Grid.toRows)
private def box22839_9_gram32_run32 : Option (Grid 12) := box22839_9_gram32_run32Rows.map Grid.ofRows
private theorem box22839_9_gram32_run32_eq : (box22839_9_gram32_run0.bind (run row22839Orientation.signs 13 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574)) = box22839_9_gram32_run32 := by decide +kernel

private theorem box22839_9_gram32_run : box22839_9_gram31_left.bind (run row22839Orientation.signs 45 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b095b054b0626490b460b2659853b06260526540b9a68475b2656052649095406540605275324051853165405310) = box22839_9_gram32_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b095b054b0626490b460b2659853b06260526540b9a68475b2656052649095406540605275324051853165405310 box22839_9_gram32_run0_eq (box22839_9_gram32_run32_eq)

def box22839_9_gram32 : Tree 12 := .close 45 0xb4858475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b095b054b0626490b460b2659853b06260526540b9a68475b2656052649095406540605275324051853165405310
private theorem box22839_9_gram32_checked : box22839_9_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram32_run (by decide +kernel)

private theorem box22839_9_gram33_run : box22839_9_gram31_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram31_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram31_right

private def box22839_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram31_right 0 0 4 5 (111411964044234) false).map Grid.toRows)
private def box22839_9_gram33_left : Option (Grid 12) := box22839_9_gram33_leftRows.map Grid.ofRows
private theorem box22839_9_gram33_left_eq : splitChild? row22839Orientation.signs box22839_9_gram31_right 0 0 4 5 (111411964044234) false = box22839_9_gram33_left := by decide +kernel

private def box22839_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram31_right 0 0 4 5 (111411964044234) true).map Grid.toRows)
private def box22839_9_gram33_right : Option (Grid 12) := box22839_9_gram33_rightRows.map Grid.ofRows
private theorem box22839_9_gram33_right_eq : splitChild? row22839Orientation.signs box22839_9_gram31_right 0 0 4 5 (111411964044234) true = box22839_9_gram33_right := by decide +kernel

private def box22839_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram33_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_9_gram34_run0 : Option (Grid 12) := box22839_9_gram34_run0Rows.map Grid.ofRows
private theorem box22839_9_gram34_run0_eq : (box22839_9_gram33_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_9_gram34_run0 := by decide +kernel

private theorem box22839_9_gram34_run : box22839_9_gram33_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_9_gram34_run0 :=
  box22839_9_gram34_run0_eq

private def box22839_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram34_run0 0 0 0 5 (202396247989941) false).map Grid.toRows)
private def box22839_9_gram34_left : Option (Grid 12) := box22839_9_gram34_leftRows.map Grid.ofRows
private theorem box22839_9_gram34_left_eq : splitChild? row22839Orientation.signs box22839_9_gram34_run0 0 0 0 5 (202396247989941) false = box22839_9_gram34_left := by decide +kernel

private def box22839_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram34_run0 0 0 0 5 (202396247989941) true).map Grid.toRows)
private def box22839_9_gram34_right : Option (Grid 12) := box22839_9_gram34_rightRows.map Grid.ofRows
private theorem box22839_9_gram34_right_eq : splitChild? row22839Orientation.signs box22839_9_gram34_run0 0 0 0 5 (202396247989941) true = box22839_9_gram34_right := by decide +kernel

private def box22839_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram34_left.bind (run row22839Orientation.signs 32 0x65baa5b6a6b5a674a574a7547642753264906540a5b6a6b5a674a5744253a74360527642a5326490425065403210a274a35473544253a743a2436052753273514351405142503250215065405310))).map Grid.toRows)
private def box22839_9_gram35_run0 : Option (Grid 12) := box22839_9_gram35_run0Rows.map Grid.ofRows
private theorem box22839_9_gram35_run0_eq : (box22839_9_gram34_left.bind (run row22839Orientation.signs 32 0x65baa5b6a6b5a674a574a7547642753264906540a5b6a6b5a674a5744253a74360527642a5326490425065403210a274a35473544253a743a2436052753273514351405142503250215065405310)) = box22839_9_gram35_run0 := by decide +kernel

private def box22839_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram35_run0.bind (run row22839Orientation.signs 7 0x65baa5b6a6b5a674a574a7547642))).map Grid.toRows)
private def box22839_9_gram35_run32 : Option (Grid 12) := box22839_9_gram35_run32Rows.map Grid.ofRows
private theorem box22839_9_gram35_run32_eq : (box22839_9_gram35_run0.bind (run row22839Orientation.signs 7 0x65baa5b6a6b5a674a574a7547642)) = box22839_9_gram35_run32 := by decide +kernel

private theorem box22839_9_gram35_run : box22839_9_gram34_left.bind (run row22839Orientation.signs 39 0x65baa5b6a6b5a674a574a7547642753264906540a5b6a6b5a674a5744253a74360527642a5326490425065403210a274a35473544253a743a2436052753273514351405142503250215065405310) = box22839_9_gram35_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x65baa5b6a6b5a674a574a7547642753264906540a5b6a6b5a674a5744253a74360527642a5326490425065403210a274a35473544253a743a2436052753273514351405142503250215065405310 box22839_9_gram35_run0_eq (box22839_9_gram35_run32_eq)

def box22839_9_gram35 : Tree 12 := .close 39 0x65baa5b6a6b5a674a574a7547642753264906540a5b6a6b5a674a5744253a74360527642a5326490425065403210a274a35473544253a743a2436052753273514351405142503250215065405310
private theorem box22839_9_gram35_checked : box22839_9_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram35_run (by decide +kernel)

private def box22839_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram34_right.bind (run row22839Orientation.signs 24 0x8043804284bab89585328271b960b4607154b05498534253b043605275323210b9a6b495b35495434351215065405310))).map Grid.toRows)
private def box22839_9_gram36_run0 : Option (Grid 12) := box22839_9_gram36_run0Rows.map Grid.ofRows
private theorem box22839_9_gram36_run0_eq : (box22839_9_gram34_right.bind (run row22839Orientation.signs 24 0x8043804284bab89585328271b960b4607154b05498534253b043605275323210b9a6b495b35495434351215065405310)) = box22839_9_gram36_run0 := by decide +kernel

private theorem box22839_9_gram36_run : box22839_9_gram34_right.bind (run row22839Orientation.signs 24 0x8043804284bab89585328271b960b4607154b05498534253b043605275323210b9a6b495b35495434351215065405310) = box22839_9_gram36_run0 :=
  box22839_9_gram36_run0_eq

def box22839_9_gram36 : Tree 12 := .close 24 0x8043804284bab89585328271b960b4607154b05498534253b043605275323210b9a6b495b35495434351215065405310
private theorem box22839_9_gram36_checked : box22839_9_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram36_run (by decide +kernel)

def box22839_9_gram34 : Tree 12 := .split 1 0x4051 0 5 (202396247989941) box22839_9_gram35 box22839_9_gram36
private theorem box22839_9_gram34_checked : box22839_9_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram34_run box22839_9_gram34_left_eq box22839_9_gram34_right_eq box22839_9_gram35_checked box22839_9_gram36_checked

private theorem box22839_9_gram37_run : box22839_9_gram33_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram33_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram33_right

private def box22839_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram33_right 0 0 0 5 (202396247989941) false).map Grid.toRows)
private def box22839_9_gram37_left : Option (Grid 12) := box22839_9_gram37_leftRows.map Grid.ofRows
private theorem box22839_9_gram37_left_eq : splitChild? row22839Orientation.signs box22839_9_gram33_right 0 0 0 5 (202396247989941) false = box22839_9_gram37_left := by decide +kernel

private def box22839_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram33_right 0 0 0 5 (202396247989941) true).map Grid.toRows)
private def box22839_9_gram37_right : Option (Grid 12) := box22839_9_gram37_rightRows.map Grid.ofRows
private theorem box22839_9_gram37_right_eq : splitChild? row22839Orientation.signs box22839_9_gram33_right 0 0 0 5 (202396247989941) true = box22839_9_gram37_right := by decide +kernel

private def box22839_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram37_left.bind (run row22839Orientation.signs 27 0x8043804284bab895985385328271b960b460b9a67154b0544253b0436052b495b3549543753273514351405132502150954065405310))).map Grid.toRows)
private def box22839_9_gram38_run0 : Option (Grid 12) := box22839_9_gram38_run0Rows.map Grid.ofRows
private theorem box22839_9_gram38_run0_eq : (box22839_9_gram37_left.bind (run row22839Orientation.signs 27 0x8043804284bab895985385328271b960b460b9a67154b0544253b0436052b495b3549543753273514351405132502150954065405310)) = box22839_9_gram38_run0 := by decide +kernel

private theorem box22839_9_gram38_run : box22839_9_gram37_left.bind (run row22839Orientation.signs 27 0x8043804284bab895985385328271b960b460b9a67154b0544253b0436052b495b3549543753273514351405132502150954065405310) = box22839_9_gram38_run0 :=
  box22839_9_gram38_run0_eq

def box22839_9_gram38 : Tree 12 := .close 27 0x8043804284bab895985385328271b960b460b9a67154b0544253b0436052b495b3549543753273514351405132502150954065405310
private theorem box22839_9_gram38_checked : box22839_9_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram38_run (by decide +kernel)

private def box22839_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram37_right.bind (run row22839Orientation.signs 22 0x8043804284bab89585328271b960b460b0957154b05498534253b043b9a6b495b35495434351405132505310))).map Grid.toRows)
private def box22839_9_gram39_run0 : Option (Grid 12) := box22839_9_gram39_run0Rows.map Grid.ofRows
private theorem box22839_9_gram39_run0_eq : (box22839_9_gram37_right.bind (run row22839Orientation.signs 22 0x8043804284bab89585328271b960b460b0957154b05498534253b043b9a6b495b35495434351405132505310)) = box22839_9_gram39_run0 := by decide +kernel

private theorem box22839_9_gram39_run : box22839_9_gram37_right.bind (run row22839Orientation.signs 22 0x8043804284bab89585328271b960b460b0957154b05498534253b043b9a6b495b35495434351405132505310) = box22839_9_gram39_run0 :=
  box22839_9_gram39_run0_eq

def box22839_9_gram39 : Tree 12 := .close 22 0x8043804284bab89585328271b960b460b0957154b05498534253b043b9a6b495b35495434351405132505310
private theorem box22839_9_gram39_checked : box22839_9_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram39_run (by decide +kernel)

def box22839_9_gram37 : Tree 12 := .split 0 0x0 0 5 (202396247989941) box22839_9_gram38 box22839_9_gram39
private theorem box22839_9_gram37_checked : box22839_9_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram37_run box22839_9_gram37_left_eq box22839_9_gram37_right_eq box22839_9_gram38_checked box22839_9_gram39_checked

def box22839_9_gram33 : Tree 12 := .split 0 0x0 4 5 (111411964044234) box22839_9_gram34 box22839_9_gram37
private theorem box22839_9_gram33_checked : box22839_9_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram33_run box22839_9_gram33_left_eq box22839_9_gram33_right_eq box22839_9_gram34_checked box22839_9_gram37_checked

def box22839_9_gram31 : Tree 12 := .split 0 0x0 0 5 (197310253772042) box22839_9_gram32 box22839_9_gram33
private theorem box22839_9_gram31_checked : box22839_9_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram31_run box22839_9_gram31_left_eq box22839_9_gram31_right_eq box22839_9_gram32_checked box22839_9_gram33_checked

def box22839_9_gram25 : Tree 12 := .split 5 0x75323210215321505310 4 5 (105822826171425) box22839_9_gram26 box22839_9_gram31
private theorem box22839_9_gram25_checked : box22839_9_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram25_run box22839_9_gram25_left_eq box22839_9_gram25_right_eq box22839_9_gram26_checked box22839_9_gram31_checked

def box22839_9_gram21 : Tree 12 := .split 2 0x64904051 0 5 (187138265336244) box22839_9_gram22 box22839_9_gram25
private theorem box22839_9_gram21_checked : box22839_9_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram21_run box22839_9_gram21_left_eq box22839_9_gram21_right_eq box22839_9_gram22_checked box22839_9_gram25_checked

def box22839_9_gram13 : Tree 12 := .split 0 0x0 4 5 (94644550425807) box22839_9_gram14 box22839_9_gram21
private theorem box22839_9_gram13_checked : box22839_9_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram13_run box22839_9_gram13_left_eq box22839_9_gram13_right_eq box22839_9_gram14_checked box22839_9_gram21_checked

def box22839_9_gram11 : Tree 12 := .split 0 0x0 0 5 (166794288464647) box22839_9_gram12 box22839_9_gram13
private theorem box22839_9_gram11_checked : box22839_9_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram11_run box22839_9_gram11_left_eq box22839_9_gram11_right_eq box22839_9_gram12_checked box22839_9_gram13_checked

def box22839_9_gram1 : Tree 12 := .split 4 0x2130321021539541 4 5 (72287998934570) box22839_9_gram2 box22839_9_gram11
theorem box22839_9_gram1_checked : box22839_9_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram1_run box22839_9_gram1_left_eq box22839_9_gram1_right_eq box22839_9_gram2_checked box22839_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

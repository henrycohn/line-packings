module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00.Bounds

/-! # Gram checks for row 29675 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29675_0_gram6_run : box29675_0_gram0_right.bind (run row29675Orientation.signs 0 0x0) = box29675_0_gram0_right :=
  run_from_zero row29675Orientation.signs 0 box29675_0_gram0_right

private def box29675_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram0_right 0 0 0 8 (111320701832466) false).map Grid.toRows)
private def box29675_0_gram6_left : Option (Grid 12) := box29675_0_gram6_leftRows.map Grid.ofRows
private theorem box29675_0_gram6_left_eq : splitChild? row29675Orientation.signs box29675_0_gram0_right 0 0 0 8 (111320701832466) false = box29675_0_gram6_left := by decide +kernel

private def box29675_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram0_right 0 0 0 8 (111320701832466) true).map Grid.toRows)
private def box29675_0_gram6_right : Option (Grid 12) := box29675_0_gram6_rightRows.map Grid.ofRows
private theorem box29675_0_gram6_right_eq : splitChild? row29675Orientation.signs box29675_0_gram0_right 0 0 0 8 (111320701832466) true = box29675_0_gram6_right := by decide +kernel

private def box29675_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram6_left.bind (run row29675Orientation.signs 5 0xa586a840a87480728740))).map Grid.toRows)
private def box29675_0_gram7_run0 : Option (Grid 12) := box29675_0_gram7_run0Rows.map Grid.ofRows
private theorem box29675_0_gram7_run0_eq : (box29675_0_gram6_left.bind (run row29675Orientation.signs 5 0xa586a840a87480728740)) = box29675_0_gram7_run0 := by decide +kernel

private theorem box29675_0_gram7_run : box29675_0_gram6_left.bind (run row29675Orientation.signs 5 0xa586a840a87480728740) = box29675_0_gram7_run0 :=
  box29675_0_gram7_run0_eq

private def box29675_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram7_run0 0 0 1 8 (-61246738316794) false).map Grid.toRows)
private def box29675_0_gram7_left : Option (Grid 12) := box29675_0_gram7_leftRows.map Grid.ofRows
private theorem box29675_0_gram7_left_eq : splitChild? row29675Orientation.signs box29675_0_gram7_run0 0 0 1 8 (-61246738316794) false = box29675_0_gram7_left := by decide +kernel

private def box29675_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram7_run0 0 0 1 8 (-61246738316794) true).map Grid.toRows)
private def box29675_0_gram7_right : Option (Grid 12) := box29675_0_gram7_rightRows.map Grid.ofRows
private theorem box29675_0_gram7_right_eq : splitChild? row29675Orientation.signs box29675_0_gram7_run0 0 0 1 8 (-61246738316794) true = box29675_0_gram7_right := by decide +kernel

private def box29675_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram7_left.bind (run row29675Orientation.signs 3 0xb485b8915481))).map Grid.toRows)
private def box29675_0_gram8_run0 : Option (Grid 12) := box29675_0_gram8_run0Rows.map Grid.ofRows
private theorem box29675_0_gram8_run0_eq : (box29675_0_gram7_left.bind (run row29675Orientation.signs 3 0xb485b8915481)) = box29675_0_gram8_run0 := by decide +kernel

private theorem box29675_0_gram8_run : box29675_0_gram7_left.bind (run row29675Orientation.signs 3 0xb485b8915481) = box29675_0_gram8_run0 :=
  box29675_0_gram8_run0_eq

private def box29675_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram8_run0 0 0 0 8 (77440947455136) false).map Grid.toRows)
private def box29675_0_gram8_left : Option (Grid 12) := box29675_0_gram8_leftRows.map Grid.ofRows
private theorem box29675_0_gram8_left_eq : splitChild? row29675Orientation.signs box29675_0_gram8_run0 0 0 0 8 (77440947455136) false = box29675_0_gram8_left := by decide +kernel

private def box29675_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram8_run0 0 0 0 8 (77440947455136) true).map Grid.toRows)
private def box29675_0_gram8_right : Option (Grid 12) := box29675_0_gram8_rightRows.map Grid.ofRows
private theorem box29675_0_gram8_right_eq : splitChild? row29675Orientation.signs box29675_0_gram8_run0 0 0 0 8 (77440947455136) true = box29675_0_gram8_right := by decide +kernel

private def box29675_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720))).map Grid.toRows)
private def box29675_0_gram9_run0 : Option (Grid 12) := box29675_0_gram9_run0Rows.map Grid.ofRows
private theorem box29675_0_gram9_run0_eq : (box29675_0_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720)) = box29675_0_gram9_run0 := by decide +kernel

private theorem box29675_0_gram9_run : box29675_0_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720) = box29675_0_gram9_run0 :=
  box29675_0_gram9_run0_eq

def box29675_0_gram9 : Tree 12 := .close 6 0x871071848174718087408720
private theorem box29675_0_gram9_checked : box29675_0_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram9_run (by decide +kernel)

private def box29675_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram8_right.bind (run row29675Orientation.signs 10 0xb06276806087b09490a47680a470872060877082))).map Grid.toRows)
private def box29675_0_gram10_run0 : Option (Grid 12) := box29675_0_gram10_run0Rows.map Grid.ofRows
private theorem box29675_0_gram10_run0_eq : (box29675_0_gram8_right.bind (run row29675Orientation.signs 10 0xb06276806087b09490a47680a470872060877082)) = box29675_0_gram10_run0 := by decide +kernel

private theorem box29675_0_gram10_run : box29675_0_gram8_right.bind (run row29675Orientation.signs 10 0xb06276806087b09490a47680a470872060877082) = box29675_0_gram10_run0 :=
  box29675_0_gram10_run0_eq

private def box29675_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram10_run0 0 0 1 8 (-85065168438236) false).map Grid.toRows)
private def box29675_0_gram10_left : Option (Grid 12) := box29675_0_gram10_leftRows.map Grid.ofRows
private theorem box29675_0_gram10_left_eq : splitChild? row29675Orientation.signs box29675_0_gram10_run0 0 0 1 8 (-85065168438236) false = box29675_0_gram10_left := by decide +kernel

private def box29675_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram10_run0 0 0 1 8 (-85065168438236) true).map Grid.toRows)
private def box29675_0_gram10_right : Option (Grid 12) := box29675_0_gram10_rightRows.map Grid.ofRows
private theorem box29675_0_gram10_right_eq : splitChild? row29675Orientation.signs box29675_0_gram10_run0 0 0 1 8 (-85065168438236) true = box29675_0_gram10_right := by decide +kernel

private def box29675_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram10_left.bind (run row29675Orientation.signs 32 0x70b5b075b0a4b094758487b1b891b781b485b185b891b871b7a6b185b871ba40b7a6b485b185b871ba40b7a6b485b185b871ba40b7a6b094ba40b485b1857184b8915481))).map Grid.toRows)
private def box29675_0_gram11_run0 : Option (Grid 12) := box29675_0_gram11_run0Rows.map Grid.ofRows
private theorem box29675_0_gram11_run0_eq : (box29675_0_gram10_left.bind (run row29675Orientation.signs 32 0x70b5b075b0a4b094758487b1b891b781b485b185b891b871b7a6b185b871ba40b7a6b485b185b871ba40b7a6b485b185b871ba40b7a6b094ba40b485b1857184b8915481)) = box29675_0_gram11_run0 := by decide +kernel

private def box29675_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram11_run0.bind (run row29675Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box29675_0_gram11_run32 : Option (Grid 12) := box29675_0_gram11_run32Rows.map Grid.ofRows
private theorem box29675_0_gram11_run32_eq : (box29675_0_gram11_run0.bind (run row29675Orientation.signs 2 0x70b5b075)) = box29675_0_gram11_run32 := by decide +kernel

private theorem box29675_0_gram11_run : box29675_0_gram10_left.bind (run row29675Orientation.signs 34 0x70b5b075b0a4b094758487b1b891b781b485b185b891b871b7a6b185b871ba40b7a6b485b185b871ba40b7a6b485b185b871ba40b7a6b094ba40b485b1857184b8915481) = box29675_0_gram11_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x70b5b075b0a4b094758487b1b891b781b485b185b891b871b7a6b185b871ba40b7a6b485b185b871ba40b7a6b485b185b871ba40b7a6b094ba40b485b1857184b8915481 box29675_0_gram11_run0_eq (box29675_0_gram11_run32_eq)

def box29675_0_gram11 : Tree 12 := .close 34 0x70b5b075b0a4b094758487b1b891b781b485b185b891b871b7a6b185b871ba40b7a6b485b185b871ba40b7a6b485b185b871ba40b7a6b094ba40b485b1857184b8915481
private theorem box29675_0_gram11_checked : box29675_0_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram11_run (by decide +kernel)

private def box29675_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram10_right.bind (run row29675Orientation.signs 7 0xa470b48590a4a893548140818310))).map Grid.toRows)
private def box29675_0_gram12_run0 : Option (Grid 12) := box29675_0_gram12_run0Rows.map Grid.ofRows
private theorem box29675_0_gram12_run0_eq : (box29675_0_gram10_right.bind (run row29675Orientation.signs 7 0xa470b48590a4a893548140818310)) = box29675_0_gram12_run0 := by decide +kernel

private theorem box29675_0_gram12_run : box29675_0_gram10_right.bind (run row29675Orientation.signs 7 0xa470b48590a4a893548140818310) = box29675_0_gram12_run0 :=
  box29675_0_gram12_run0_eq

private def box29675_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram12_run0 0 0 0 8 (94380824643801) false).map Grid.toRows)
private def box29675_0_gram12_left : Option (Grid 12) := box29675_0_gram12_leftRows.map Grid.ofRows
private theorem box29675_0_gram12_left_eq : splitChild? row29675Orientation.signs box29675_0_gram12_run0 0 0 0 8 (94380824643801) false = box29675_0_gram12_left := by decide +kernel

private def box29675_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram12_run0 0 0 0 8 (94380824643801) true).map Grid.toRows)
private def box29675_0_gram12_right : Option (Grid 12) := box29675_0_gram12_rightRows.map Grid.ofRows
private theorem box29675_0_gram12_right_eq : splitChild? row29675Orientation.signs box29675_0_gram12_run0 0 0 0 8 (94380824643801) true = box29675_0_gram12_right := by decide +kernel

private def box29675_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram12_left.bind (run row29675Orientation.signs 2 0x80938310))).map Grid.toRows)
private def box29675_0_gram13_run0 : Option (Grid 12) := box29675_0_gram13_run0Rows.map Grid.ofRows
private theorem box29675_0_gram13_run0_eq : (box29675_0_gram12_left.bind (run row29675Orientation.signs 2 0x80938310)) = box29675_0_gram13_run0 := by decide +kernel

private theorem box29675_0_gram13_run : box29675_0_gram12_left.bind (run row29675Orientation.signs 2 0x80938310) = box29675_0_gram13_run0 :=
  box29675_0_gram13_run0_eq

def box29675_0_gram13 : Tree 12 := .close 2 0x80938310
private theorem box29675_0_gram13_checked : box29675_0_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram13_run (by decide +kernel)

private def box29675_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram12_right.bind (run row29675Orientation.signs 32 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470a8406087a5b690a47584a09370826572502187a07680a4802180a470ba40a9408740a540213060a890a4b0947584a893a09390834081a9803280a84087208310))).map Grid.toRows)
private def box29675_0_gram14_run0 : Option (Grid 12) := box29675_0_gram14_run0Rows.map Grid.ofRows
private theorem box29675_0_gram14_run0_eq : (box29675_0_gram12_right.bind (run row29675Orientation.signs 32 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470a8406087a5b690a47584a09370826572502187a07680a4802180a470ba40a9408740a540213060a890a4b0947584a893a09390834081a9803280a84087208310)) = box29675_0_gram14_run0 := by decide +kernel

private def box29675_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram14_run0.bind (run row29675Orientation.signs 15 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470))).map Grid.toRows)
private def box29675_0_gram14_run32 : Option (Grid 12) := box29675_0_gram14_run32Rows.map Grid.ofRows
private theorem box29675_0_gram14_run32_eq : (box29675_0_gram14_run0.bind (run row29675Orientation.signs 15 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470)) = box29675_0_gram14_run32 := by decide +kernel

private theorem box29675_0_gram14_run : box29675_0_gram12_right.bind (run row29675Orientation.signs 47 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470a8406087a5b690a47584a09370826572502187a07680a4802180a470ba40a9408740a540213060a890a4b0947584a893a09390834081a9803280a84087208310) = box29675_0_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 15 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470a8406087a5b690a47584a09370826572502187a07680a4802180a470ba40a9408740a540213060a890a4b0947584a893a09390834081a9803280a84087208310 box29675_0_gram14_run0_eq (box29675_0_gram14_run32_eq)

def box29675_0_gram14 : Tree 12 := .close 47 0x52b6b2a5ba85a275a5847584a893657287a075a083907680a480a280a470a8406087a5b690a47584a09370826572502187a07680a4802180a470ba40a9408740a540213060a890a4b0947584a893a09390834081a9803280a84087208310
private theorem box29675_0_gram14_checked : box29675_0_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram14_run (by decide +kernel)

def box29675_0_gram12 : Tree 12 := .split 7 0xa470b48590a4a893548140818310 0 8 (94380824643801) box29675_0_gram13 box29675_0_gram14
private theorem box29675_0_gram12_checked : box29675_0_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram12_run box29675_0_gram12_left_eq box29675_0_gram12_right_eq box29675_0_gram13_checked box29675_0_gram14_checked

def box29675_0_gram10 : Tree 12 := .split 10 0xb06276806087b09490a47680a470872060877082 1 8 (-85065168438236) box29675_0_gram11 box29675_0_gram12
private theorem box29675_0_gram10_checked : box29675_0_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram10_run box29675_0_gram10_left_eq box29675_0_gram10_right_eq box29675_0_gram11_checked box29675_0_gram12_checked

def box29675_0_gram8 : Tree 12 := .split 3 0xb485b8915481 0 8 (77440947455136) box29675_0_gram9 box29675_0_gram10
private theorem box29675_0_gram8_checked : box29675_0_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram8_run box29675_0_gram8_left_eq box29675_0_gram8_right_eq box29675_0_gram9_checked box29675_0_gram10_checked

private def box29675_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram7_right.bind (run row29675Orientation.signs 4 0x8093831080938310))).map Grid.toRows)
private def box29675_0_gram15_run0 : Option (Grid 12) := box29675_0_gram15_run0Rows.map Grid.ofRows
private theorem box29675_0_gram15_run0_eq : (box29675_0_gram7_right.bind (run row29675Orientation.signs 4 0x8093831080938310)) = box29675_0_gram15_run0 := by decide +kernel

private theorem box29675_0_gram15_run : box29675_0_gram7_right.bind (run row29675Orientation.signs 4 0x8093831080938310) = box29675_0_gram15_run0 :=
  box29675_0_gram15_run0_eq

def box29675_0_gram15 : Tree 12 := .close 4 0x8093831080938310
private theorem box29675_0_gram15_checked : box29675_0_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram15_run (by decide +kernel)

def box29675_0_gram7 : Tree 12 := .split 5 0xa586a840a87480728740 1 8 (-61246738316794) box29675_0_gram8 box29675_0_gram15
private theorem box29675_0_gram7_checked : box29675_0_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram7_run box29675_0_gram7_left_eq box29675_0_gram7_right_eq box29675_0_gram8_checked box29675_0_gram15_checked

private def box29675_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram6_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_0_gram16_run0 : Option (Grid 12) := box29675_0_gram16_run0Rows.map Grid.ofRows
private theorem box29675_0_gram16_run0_eq : (box29675_0_gram6_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_0_gram16_run0 := by decide +kernel

private theorem box29675_0_gram16_run : box29675_0_gram6_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_0_gram16_run0 :=
  box29675_0_gram16_run0_eq

private def box29675_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram16_run0 0 0 1 8 (-61246738316794) false).map Grid.toRows)
private def box29675_0_gram16_left : Option (Grid 12) := box29675_0_gram16_leftRows.map Grid.ofRows
private theorem box29675_0_gram16_left_eq : splitChild? row29675Orientation.signs box29675_0_gram16_run0 0 0 1 8 (-61246738316794) false = box29675_0_gram16_left := by decide +kernel

private def box29675_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram16_run0 0 0 1 8 (-61246738316794) true).map Grid.toRows)
private def box29675_0_gram16_right : Option (Grid 12) := box29675_0_gram16_rightRows.map Grid.ofRows
private theorem box29675_0_gram16_right_eq : splitChild? row29675Orientation.signs box29675_0_gram16_run0 0 0 1 8 (-61246738316794) true = box29675_0_gram16_right := by decide +kernel

private def box29675_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram16_left.bind (run row29675Orientation.signs 7 0xa541a174954175847184b8915481))).map Grid.toRows)
private def box29675_0_gram17_run0 : Option (Grid 12) := box29675_0_gram17_run0Rows.map Grid.ofRows
private theorem box29675_0_gram17_run0_eq : (box29675_0_gram16_left.bind (run row29675Orientation.signs 7 0xa541a174954175847184b8915481)) = box29675_0_gram17_run0 := by decide +kernel

private theorem box29675_0_gram17_run : box29675_0_gram16_left.bind (run row29675Orientation.signs 7 0xa541a174954175847184b8915481) = box29675_0_gram17_run0 :=
  box29675_0_gram17_run0_eq

private def box29675_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram17_run0 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box29675_0_gram17_left : Option (Grid 12) := box29675_0_gram17_leftRows.map Grid.ofRows
private theorem box29675_0_gram17_left_eq : splitChild? row29675Orientation.signs box29675_0_gram17_run0 0 0 0 8 (157739010438956) false = box29675_0_gram17_left := by decide +kernel

private def box29675_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram17_run0 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box29675_0_gram17_right : Option (Grid 12) := box29675_0_gram17_rightRows.map Grid.ofRows
private theorem box29675_0_gram17_right_eq : splitChild? row29675Orientation.signs box29675_0_gram17_run0 0 0 0 8 (157739010438956) true = box29675_0_gram17_right := by decide +kernel

private theorem box29675_0_gram18_run : box29675_0_gram17_left.bind (run row29675Orientation.signs 0 0x0) = box29675_0_gram17_left :=
  run_from_zero row29675Orientation.signs 0 box29675_0_gram17_left

private def box29675_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram17_left 0 0 1 8 (-85065168438236) false).map Grid.toRows)
private def box29675_0_gram18_left : Option (Grid 12) := box29675_0_gram18_leftRows.map Grid.ofRows
private theorem box29675_0_gram18_left_eq : splitChild? row29675Orientation.signs box29675_0_gram17_left 0 0 1 8 (-85065168438236) false = box29675_0_gram18_left := by decide +kernel

private def box29675_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram17_left 0 0 1 8 (-85065168438236) true).map Grid.toRows)
private def box29675_0_gram18_right : Option (Grid 12) := box29675_0_gram18_rightRows.map Grid.ofRows
private theorem box29675_0_gram18_right_eq : splitChild? row29675Orientation.signs box29675_0_gram17_left 0 0 1 8 (-85065168438236) true = box29675_0_gram18_right := by decide +kernel

private def box29675_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram18_left.bind (run row29675Orientation.signs 13 0xa8414350a150ba40a540b485b185b0947184b891548190815081))).map Grid.toRows)
private def box29675_0_gram19_run0 : Option (Grid 12) := box29675_0_gram19_run0Rows.map Grid.ofRows
private theorem box29675_0_gram19_run0_eq : (box29675_0_gram18_left.bind (run row29675Orientation.signs 13 0xa8414350a150ba40a540b485b185b0947184b891548190815081)) = box29675_0_gram19_run0 := by decide +kernel

private theorem box29675_0_gram19_run : box29675_0_gram18_left.bind (run row29675Orientation.signs 13 0xa8414350a150ba40a540b485b185b0947184b891548190815081) = box29675_0_gram19_run0 :=
  box29675_0_gram19_run0_eq

private def box29675_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram19_run0 0 0 0 8 (134529856135711) false).map Grid.toRows)
private def box29675_0_gram19_left : Option (Grid 12) := box29675_0_gram19_leftRows.map Grid.ofRows
private theorem box29675_0_gram19_left_eq : splitChild? row29675Orientation.signs box29675_0_gram19_run0 0 0 0 8 (134529856135711) false = box29675_0_gram19_left := by decide +kernel

private def box29675_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram19_run0 0 0 0 8 (134529856135711) true).map Grid.toRows)
private def box29675_0_gram19_right : Option (Grid 12) := box29675_0_gram19_rightRows.map Grid.ofRows
private theorem box29675_0_gram19_right_eq : splitChild? row29675Orientation.signs box29675_0_gram19_run0 0 0 0 8 (134529856135711) true = box29675_0_gram19_right := by decide +kernel

private def box29675_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram19_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_0_gram20_run0 : Option (Grid 12) := box29675_0_gram20_run0Rows.map Grid.ofRows
private theorem box29675_0_gram20_run0_eq : (box29675_0_gram19_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_0_gram20_run0 := by decide +kernel

private theorem box29675_0_gram20_run : box29675_0_gram19_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_0_gram20_run0 :=
  box29675_0_gram20_run0_eq

private def box29675_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram20_run0 0 0 1 8 (-96974383498957) false).map Grid.toRows)
private def box29675_0_gram20_left : Option (Grid 12) := box29675_0_gram20_leftRows.map Grid.ofRows
private theorem box29675_0_gram20_left_eq : splitChild? row29675Orientation.signs box29675_0_gram20_run0 0 0 1 8 (-96974383498957) false = box29675_0_gram20_left := by decide +kernel

private def box29675_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram20_run0 0 0 1 8 (-96974383498957) true).map Grid.toRows)
private def box29675_0_gram20_right : Option (Grid 12) := box29675_0_gram20_rightRows.map Grid.ofRows
private theorem box29675_0_gram20_right_eq : splitChild? row29675Orientation.signs box29675_0_gram20_run0 0 0 1 8 (-96974383498957) true = box29675_0_gram20_right := by decide +kernel

private def box29675_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram20_left.bind (run row29675Orientation.signs 32 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a071a02180ba50b450a450a2503250a5407540a5b6b185b094a184718465835283a1836382b052b89154815381908150814081a841803187a03280a180a8108310))).map Grid.toRows)
private def box29675_0_gram21_run0 : Option (Grid 12) := box29675_0_gram21_run0Rows.map Grid.ofRows
private theorem box29675_0_gram21_run0_eq : (box29675_0_gram20_left.bind (run row29675Orientation.signs 32 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a071a02180ba50b450a450a2503250a5407540a5b6b185b094a184718465835283a1836382b052b89154815381908150814081a841803187a03280a180a8108310)) = box29675_0_gram21_run0 := by decide +kernel

private def box29675_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram21_run0.bind (run row29675Orientation.signs 11 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a0))).map Grid.toRows)
private def box29675_0_gram21_run32 : Option (Grid 12) := box29675_0_gram21_run32Rows.map Grid.ofRows
private theorem box29675_0_gram21_run32_eq : (box29675_0_gram21_run0.bind (run row29675Orientation.signs 11 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a0)) = box29675_0_gram21_run32 := by decide +kernel

private theorem box29675_0_gram21_run : box29675_0_gram20_left.bind (run row29675Orientation.signs 43 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a071a02180ba50b450a450a2503250a5407540a5b6b185b094a184718465835283a1836382b052b89154815381908150814081a841803187a03280a180a8108310) = box29675_0_gram21_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a071a02180ba50b450a450a2503250a5407540a5b6b185b094a184718465835283a1836382b052b89154815381908150814081a841803187a03280a180a8108310 box29675_0_gram21_run0_eq (box29675_0_gram21_run32_eq)

def box29675_0_gram21 : Tree 12 := .close 43 0x75a3a5b2ba527352a2b1b281a271b841534175a0b4a071a02180ba50b450a450a2503250a5407540a5b6b185b094a184718465835283a1836382b052b89154815381908150814081a841803187a03280a180a8108310
private theorem box29675_0_gram21_checked : box29675_0_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram21_run (by decide +kernel)

private def box29675_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram20_right.bind (run row29675Orientation.signs 21 0xa84171a0a470ba4097407540b09497a3a953a1525341403173504350a5407540b4859581548143815081))).map Grid.toRows)
private def box29675_0_gram22_run0 : Option (Grid 12) := box29675_0_gram22_run0Rows.map Grid.ofRows
private theorem box29675_0_gram22_run0_eq : (box29675_0_gram20_right.bind (run row29675Orientation.signs 21 0xa84171a0a470ba4097407540b09497a3a953a1525341403173504350a5407540b4859581548143815081)) = box29675_0_gram22_run0 := by decide +kernel

private theorem box29675_0_gram22_run : box29675_0_gram20_right.bind (run row29675Orientation.signs 21 0xa84171a0a470ba4097407540b09497a3a953a1525341403173504350a5407540b4859581548143815081) = box29675_0_gram22_run0 :=
  box29675_0_gram22_run0_eq

private def box29675_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram22_run0 0 0 0 8 (122925278984088) false).map Grid.toRows)
private def box29675_0_gram22_left : Option (Grid 12) := box29675_0_gram22_leftRows.map Grid.ofRows
private theorem box29675_0_gram22_left_eq : splitChild? row29675Orientation.signs box29675_0_gram22_run0 0 0 0 8 (122925278984088) false = box29675_0_gram22_left := by decide +kernel

private def box29675_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram22_run0 0 0 0 8 (122925278984088) true).map Grid.toRows)
private def box29675_0_gram22_right : Option (Grid 12) := box29675_0_gram22_rightRows.map Grid.ofRows
private theorem box29675_0_gram22_right_eq : splitChild? row29675Orientation.signs box29675_0_gram22_run0 0 0 0 8 (122925278984088) true = box29675_0_gram22_right := by decide +kernel

private def box29675_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram22_left.bind (run row29675Orientation.signs 26 0x809797b5b791b781b871b85175a0b197a5b6b18597a365727352b7819781b87175a07350a5b6b7a6657265327680328087408310))).map Grid.toRows)
private def box29675_0_gram23_run0 : Option (Grid 12) := box29675_0_gram23_run0Rows.map Grid.ofRows
private theorem box29675_0_gram23_run0_eq : (box29675_0_gram22_left.bind (run row29675Orientation.signs 26 0x809797b5b791b781b871b85175a0b197a5b6b18597a365727352b7819781b87175a07350a5b6b7a6657265327680328087408310)) = box29675_0_gram23_run0 := by decide +kernel

private theorem box29675_0_gram23_run : box29675_0_gram22_left.bind (run row29675Orientation.signs 26 0x809797b5b791b781b871b85175a0b197a5b6b18597a365727352b7819781b87175a07350a5b6b7a6657265327680328087408310) = box29675_0_gram23_run0 :=
  box29675_0_gram23_run0_eq

def box29675_0_gram23 : Tree 12 := .close 26 0x809797b5b791b781b871b85175a0b197a5b6b18597a365727352b7819781b87175a07350a5b6b7a6657265327680328087408310
private theorem box29675_0_gram23_checked : box29675_0_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram23_run (by decide +kernel)

private def box29675_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram22_right.bind (run row29675Orientation.signs 32 0xb452b2a1a2714251b4a054a071a0a470ba50a450a25050a7a5b6b2a6b094718487a36583a2835283a183a0839083738270827352b052a891a981528150814081a84187a063803280a1802180a8108310))).map Grid.toRows)
private def box29675_0_gram24_run0 : Option (Grid 12) := box29675_0_gram24_run0Rows.map Grid.ofRows
private theorem box29675_0_gram24_run0_eq : (box29675_0_gram22_right.bind (run row29675Orientation.signs 32 0xb452b2a1a2714251b4a054a071a0a470ba50a450a25050a7a5b6b2a6b094718487a36583a2835283a183a0839083738270827352b052a891a981528150814081a84187a063803280a1802180a8108310)) = box29675_0_gram24_run0 := by decide +kernel

private def box29675_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram24_run0.bind (run row29675Orientation.signs 8 0xb452b2a1a2714251b4a054a071a0a470))).map Grid.toRows)
private def box29675_0_gram24_run32 : Option (Grid 12) := box29675_0_gram24_run32Rows.map Grid.ofRows
private theorem box29675_0_gram24_run32_eq : (box29675_0_gram24_run0.bind (run row29675Orientation.signs 8 0xb452b2a1a2714251b4a054a071a0a470)) = box29675_0_gram24_run32 := by decide +kernel

private theorem box29675_0_gram24_run : box29675_0_gram22_right.bind (run row29675Orientation.signs 40 0xb452b2a1a2714251b4a054a071a0a470ba50a450a25050a7a5b6b2a6b094718487a36583a2835283a183a0839083738270827352b052a891a981528150814081a84187a063803280a1802180a8108310) = box29675_0_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 8 0xb452b2a1a2714251b4a054a071a0a470ba50a450a25050a7a5b6b2a6b094718487a36583a2835283a183a0839083738270827352b052a891a981528150814081a84187a063803280a1802180a8108310 box29675_0_gram24_run0_eq (box29675_0_gram24_run32_eq)

def box29675_0_gram24 : Tree 12 := .close 40 0xb452b2a1a2714251b4a054a071a0a470ba50a450a25050a7a5b6b2a6b094718487a36583a2835283a183a0839083738270827352b052a891a981528150814081a84187a063803280a1802180a8108310
private theorem box29675_0_gram24_checked : box29675_0_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram24_run (by decide +kernel)

def box29675_0_gram22 : Tree 12 := .split 21 0xa84171a0a470ba4097407540b09497a3a953a1525341403173504350a5407540b4859581548143815081 0 8 (122925278984088) box29675_0_gram23 box29675_0_gram24
private theorem box29675_0_gram22_checked : box29675_0_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram22_run box29675_0_gram22_left_eq box29675_0_gram22_right_eq box29675_0_gram23_checked box29675_0_gram24_checked

def box29675_0_gram20 : Tree 12 := .split 1 0x6082 1 8 (-96974383498957) box29675_0_gram21 box29675_0_gram22
private theorem box29675_0_gram20_checked : box29675_0_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram20_run box29675_0_gram20_left_eq box29675_0_gram20_right_eq box29675_0_gram21_checked box29675_0_gram22_checked

private def box29675_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram19_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_0_gram25_run0 : Option (Grid 12) := box29675_0_gram25_run0Rows.map Grid.ofRows
private theorem box29675_0_gram25_run0_eq : (box29675_0_gram19_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_0_gram25_run0 := by decide +kernel

private theorem box29675_0_gram25_run : box29675_0_gram19_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_0_gram25_run0 :=
  box29675_0_gram25_run0_eq

def box29675_0_gram25 : Tree 12 := .close 1 0x8210
private theorem box29675_0_gram25_checked : box29675_0_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram25_run (by decide +kernel)

def box29675_0_gram19 : Tree 12 := .split 13 0xa8414350a150ba40a540b485b185b0947184b891548190815081 0 8 (134529856135711) box29675_0_gram20 box29675_0_gram25
private theorem box29675_0_gram19_checked : box29675_0_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram19_run box29675_0_gram19_left_eq box29675_0_gram19_right_eq box29675_0_gram20_checked box29675_0_gram25_checked

private theorem box29675_0_gram26_run : box29675_0_gram18_right.bind (run row29675Orientation.signs 0 0x0) = box29675_0_gram18_right :=
  run_from_zero row29675Orientation.signs 0 box29675_0_gram18_right

private def box29675_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram18_right 0 0 0 8 (134529856135711) false).map Grid.toRows)
private def box29675_0_gram26_left : Option (Grid 12) := box29675_0_gram26_leftRows.map Grid.ofRows
private theorem box29675_0_gram26_left_eq : splitChild? row29675Orientation.signs box29675_0_gram18_right 0 0 0 8 (134529856135711) false = box29675_0_gram26_left := by decide +kernel

private def box29675_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram18_right 0 0 0 8 (134529856135711) true).map Grid.toRows)
private def box29675_0_gram26_right : Option (Grid 12) := box29675_0_gram26_rightRows.map Grid.ofRows
private theorem box29675_0_gram26_right_eq : splitChild? row29675Orientation.signs box29675_0_gram18_right 0 0 0 8 (134529856135711) true = box29675_0_gram26_right := by decide +kernel

private def box29675_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram26_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_0_gram27_run0 : Option (Grid 12) := box29675_0_gram27_run0Rows.map Grid.ofRows
private theorem box29675_0_gram27_run0_eq : (box29675_0_gram26_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_0_gram27_run0 := by decide +kernel

private theorem box29675_0_gram27_run : box29675_0_gram26_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_0_gram27_run0 :=
  box29675_0_gram27_run0_eq

private def box29675_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram27_run0 0 0 1 8 (-73155953377515) false).map Grid.toRows)
private def box29675_0_gram27_left : Option (Grid 12) := box29675_0_gram27_leftRows.map Grid.ofRows
private theorem box29675_0_gram27_left_eq : splitChild? row29675Orientation.signs box29675_0_gram27_run0 0 0 1 8 (-73155953377515) false = box29675_0_gram27_left := by decide +kernel

private def box29675_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram27_run0 0 0 1 8 (-73155953377515) true).map Grid.toRows)
private def box29675_0_gram27_right : Option (Grid 12) := box29675_0_gram27_rightRows.map Grid.ofRows
private theorem box29675_0_gram27_right_eq : splitChild? row29675Orientation.signs box29675_0_gram27_run0 0 0 1 8 (-73155953377515) true = box29675_0_gram27_right := by decide +kernel

private def box29675_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram27_left.bind (run row29675Orientation.signs 13 0xa841ba40b094a15273504350a5407540b485b891548192815081))).map Grid.toRows)
private def box29675_0_gram28_run0 : Option (Grid 12) := box29675_0_gram28_run0Rows.map Grid.ofRows
private theorem box29675_0_gram28_run0_eq : (box29675_0_gram27_left.bind (run row29675Orientation.signs 13 0xa841ba40b094a15273504350a5407540b485b891548192815081)) = box29675_0_gram28_run0 := by decide +kernel

private theorem box29675_0_gram28_run : box29675_0_gram27_left.bind (run row29675Orientation.signs 13 0xa841ba40b094a15273504350a5407540b485b891548192815081) = box29675_0_gram28_run0 :=
  box29675_0_gram28_run0_eq

private def box29675_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram28_run0 0 0 0 8 (122925278984088) false).map Grid.toRows)
private def box29675_0_gram28_left : Option (Grid 12) := box29675_0_gram28_leftRows.map Grid.ofRows
private theorem box29675_0_gram28_left_eq : splitChild? row29675Orientation.signs box29675_0_gram28_run0 0 0 0 8 (122925278984088) false = box29675_0_gram28_left := by decide +kernel

private def box29675_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram28_run0 0 0 0 8 (122925278984088) true).map Grid.toRows)
private def box29675_0_gram28_right : Option (Grid 12) := box29675_0_gram28_rightRows.map Grid.ofRows
private theorem box29675_0_gram28_right_eq : splitChild? row29675Orientation.signs box29675_0_gram28_run0 0 0 0 8 (122925278984088) true = box29675_0_gram28_right := by decide +kernel

private def box29675_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram28_left.bind (run row29675Orientation.signs 5 0xb7a676806082a8408740))).map Grid.toRows)
private def box29675_0_gram29_run0 : Option (Grid 12) := box29675_0_gram29_run0Rows.map Grid.ofRows
private theorem box29675_0_gram29_run0_eq : (box29675_0_gram28_left.bind (run row29675Orientation.signs 5 0xb7a676806082a8408740)) = box29675_0_gram29_run0 := by decide +kernel

private theorem box29675_0_gram29_run : box29675_0_gram28_left.bind (run row29675Orientation.signs 5 0xb7a676806082a8408740) = box29675_0_gram29_run0 :=
  box29675_0_gram29_run0_eq

private def box29675_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram29_run0 0 0 1 8 (-79110560907876) false).map Grid.toRows)
private def box29675_0_gram29_left : Option (Grid 12) := box29675_0_gram29_leftRows.map Grid.ofRows
private theorem box29675_0_gram29_left_eq : splitChild? row29675Orientation.signs box29675_0_gram29_run0 0 0 1 8 (-79110560907876) false = box29675_0_gram29_left := by decide +kernel

private def box29675_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram29_run0 0 0 1 8 (-79110560907876) true).map Grid.toRows)
private def box29675_0_gram29_right : Option (Grid 12) := box29675_0_gram29_rightRows.map Grid.ofRows
private theorem box29675_0_gram29_right_eq : splitChild? row29675Orientation.signs box29675_0_gram29_run0 0 0 1 8 (-79110560907876) true = box29675_0_gram29_right := by decide +kernel

private def box29675_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram29_left.bind (run row29675Orientation.signs 32 0x70544031435075b9509895b750a7a5b6b7a690a497a365727352b781978175a07680a470974087407540a5b6b75497a36572534140317350ba407540b895b485b185758471846532b8919581948154814381508132808310))).map Grid.toRows)
private def box29675_0_gram30_run0 : Option (Grid 12) := box29675_0_gram30_run0Rows.map Grid.ofRows
private theorem box29675_0_gram30_run0_eq : (box29675_0_gram29_left.bind (run row29675Orientation.signs 32 0x70544031435075b9509895b750a7a5b6b7a690a497a365727352b781978175a07680a470974087407540a5b6b75497a36572534140317350ba407540b895b485b185758471846532b8919581948154814381508132808310)) = box29675_0_gram30_run0 := by decide +kernel

private def box29675_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram30_run0.bind (run row29675Orientation.signs 12 0x70544031435075b9509895b750a7a5b6b7a690a497a36572))).map Grid.toRows)
private def box29675_0_gram30_run32 : Option (Grid 12) := box29675_0_gram30_run32Rows.map Grid.ofRows
private theorem box29675_0_gram30_run32_eq : (box29675_0_gram30_run0.bind (run row29675Orientation.signs 12 0x70544031435075b9509895b750a7a5b6b7a690a497a36572)) = box29675_0_gram30_run32 := by decide +kernel

private theorem box29675_0_gram30_run : box29675_0_gram29_left.bind (run row29675Orientation.signs 44 0x70544031435075b9509895b750a7a5b6b7a690a497a365727352b781978175a07680a470974087407540a5b6b75497a36572534140317350ba407540b895b485b185758471846532b8919581948154814381508132808310) = box29675_0_gram30_run32 :=
  run_from_eq row29675Orientation.signs 32 12 0x70544031435075b9509895b750a7a5b6b7a690a497a365727352b781978175a07680a470974087407540a5b6b75497a36572534140317350ba407540b895b485b185758471846532b8919581948154814381508132808310 box29675_0_gram30_run0_eq (box29675_0_gram30_run32_eq)

def box29675_0_gram30 : Tree 12 := .close 44 0x70544031435075b9509895b750a7a5b6b7a690a497a365727352b781978175a07680a470974087407540a5b6b75497a36572534140317350ba407540b895b485b185758471846532b8919581948154814381508132808310
private theorem box29675_0_gram30_checked : box29675_0_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram30_run (by decide +kernel)

private def box29675_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram29_right.bind (run row29675Orientation.signs 30 0x50b750b660b5b075b0a4b09475845084b7927082653240815341403187a09280a470974063a8b48597a3a893a0939083948154814381638032808310))).map Grid.toRows)
private def box29675_0_gram31_run0 : Option (Grid 12) := box29675_0_gram31_run0Rows.map Grid.ofRows
private theorem box29675_0_gram31_run0_eq : (box29675_0_gram29_right.bind (run row29675Orientation.signs 30 0x50b750b660b5b075b0a4b09475845084b7927082653240815341403187a09280a470974063a8b48597a3a893a0939083948154814381638032808310)) = box29675_0_gram31_run0 := by decide +kernel

private theorem box29675_0_gram31_run : box29675_0_gram29_right.bind (run row29675Orientation.signs 30 0x50b750b660b5b075b0a4b09475845084b7927082653240815341403187a09280a470974063a8b48597a3a893a0939083948154814381638032808310) = box29675_0_gram31_run0 :=
  box29675_0_gram31_run0_eq

def box29675_0_gram31 : Tree 12 := .close 30 0x50b750b660b5b075b0a4b09475845084b7927082653240815341403187a09280a470974063a8b48597a3a893a0939083948154814381638032808310
private theorem box29675_0_gram31_checked : box29675_0_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram31_run (by decide +kernel)

def box29675_0_gram29 : Tree 12 := .split 5 0xb7a676806082a8408740 1 8 (-79110560907876) box29675_0_gram30 box29675_0_gram31
private theorem box29675_0_gram29_checked : box29675_0_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram29_run box29675_0_gram29_left_eq box29675_0_gram29_right_eq box29675_0_gram30_checked box29675_0_gram31_checked

private def box29675_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram28_right.bind (run row29675Orientation.signs 8 0xa4704031653243819081328087408310))).map Grid.toRows)
private def box29675_0_gram32_run0 : Option (Grid 12) := box29675_0_gram32_run0Rows.map Grid.ofRows
private theorem box29675_0_gram32_run0_eq : (box29675_0_gram28_right.bind (run row29675Orientation.signs 8 0xa4704031653243819081328087408310)) = box29675_0_gram32_run0 := by decide +kernel

private theorem box29675_0_gram32_run : box29675_0_gram28_right.bind (run row29675Orientation.signs 8 0xa4704031653243819081328087408310) = box29675_0_gram32_run0 :=
  box29675_0_gram32_run0_eq

private def box29675_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram32_run0 0 0 1 8 (-79110560907876) false).map Grid.toRows)
private def box29675_0_gram32_left : Option (Grid 12) := box29675_0_gram32_leftRows.map Grid.ofRows
private theorem box29675_0_gram32_left_eq : splitChild? row29675Orientation.signs box29675_0_gram32_run0 0 0 1 8 (-79110560907876) false = box29675_0_gram32_left := by decide +kernel

private def box29675_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram32_run0 0 0 1 8 (-79110560907876) true).map Grid.toRows)
private def box29675_0_gram32_right : Option (Grid 12) := box29675_0_gram32_rightRows.map Grid.ofRows
private theorem box29675_0_gram32_right_eq : splitChild? row29675Orientation.signs box29675_0_gram32_run0 0 0 1 8 (-79110560907876) true = box29675_0_gram32_right := by decide +kernel

private def box29675_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram32_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0ba4087407540b7a6b485b185a194b094b891a491768187415341403171a0a150ba40a940a540b895b485718461839581948154814381908150816180a8108310))).map Grid.toRows)
private def box29675_0_gram33_run0 : Option (Grid 12) := box29675_0_gram33_run0Rows.map Grid.ofRows
private theorem box29675_0_gram33_run0_eq : (box29675_0_gram32_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0ba4087407540b7a6b485b185a194b094b891a491768187415341403171a0a150ba40a940a540b895b485718461839581948154814381908150816180a8108310)) = box29675_0_gram33_run0 := by decide +kernel

private def box29675_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram33_run0.bind (run row29675Orientation.signs 11 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0))).map Grid.toRows)
private def box29675_0_gram33_run32 : Option (Grid 12) := box29675_0_gram33_run32Rows.map Grid.ofRows
private theorem box29675_0_gram33_run32_eq : (box29675_0_gram33_run0.bind (run row29675Orientation.signs 11 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0)) = box29675_0_gram33_run32 := by decide +kernel

private theorem box29675_0_gram33_run : box29675_0_gram32_left.bind (run row29675Orientation.signs 43 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0ba4087407540b7a6b485b185a194b094b891a491768187415341403171a0a150ba40a940a540b895b485718461839581948154814381908150816180a8108310) = box29675_0_gram33_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0ba4087407540b7a6b485b185a194b094b891a491768187415341403171a0a150ba40a940a540b895b485718461839581948154814381908150816180a8108310 box29675_0_gram33_run0_eq (box29675_0_gram33_run32_eq)

def box29675_0_gram33 : Tree 12 := .close 43 0xb075b0a4b094708287a1a891b7815031b7a0b4a071a0ba4087407540b7a6b485b185a194b094b891a491768187415341403171a0a150ba40a940a540b895b485718461839581948154814381908150816180a8108310
private theorem box29675_0_gram33_checked : box29675_0_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram33_run (by decide +kernel)

private def box29675_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram32_right.bind (run row29675Orientation.signs 32 0xba86b8a5ba94b853a891a841a450a8b9a5b9b3a9a9b5ba40a540a5b6b0946572a1527680a470ba40a9408740a5407540b48553414031b8959581548143815081))).map Grid.toRows)
private def box29675_0_gram34_run0 : Option (Grid 12) := box29675_0_gram34_run0Rows.map Grid.ofRows
private theorem box29675_0_gram34_run0_eq : (box29675_0_gram32_right.bind (run row29675Orientation.signs 32 0xba86b8a5ba94b853a891a841a450a8b9a5b9b3a9a9b5ba40a540a5b6b0946572a1527680a470ba40a9408740a5407540b48553414031b8959581548143815081)) = box29675_0_gram34_run0 := by decide +kernel

private theorem box29675_0_gram34_run : box29675_0_gram32_right.bind (run row29675Orientation.signs 32 0xba86b8a5ba94b853a891a841a450a8b9a5b9b3a9a9b5ba40a540a5b6b0946572a1527680a470ba40a9408740a5407540b48553414031b8959581548143815081) = box29675_0_gram34_run0 :=
  box29675_0_gram34_run0_eq

def box29675_0_gram34 : Tree 12 := .close 32 0xba86b8a5ba94b853a891a841a450a8b9a5b9b3a9a9b5ba40a540a5b6b0946572a1527680a470ba40a9408740a5407540b48553414031b8959581548143815081
private theorem box29675_0_gram34_checked : box29675_0_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram34_run (by decide +kernel)

def box29675_0_gram32 : Tree 12 := .split 8 0xa4704031653243819081328087408310 1 8 (-79110560907876) box29675_0_gram33 box29675_0_gram34
private theorem box29675_0_gram32_checked : box29675_0_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram32_run box29675_0_gram32_left_eq box29675_0_gram32_right_eq box29675_0_gram33_checked box29675_0_gram34_checked

def box29675_0_gram28 : Tree 12 := .split 13 0xa841ba40b094a15273504350a5407540b485b891548192815081 0 8 (122925278984088) box29675_0_gram29 box29675_0_gram32
private theorem box29675_0_gram28_checked : box29675_0_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram28_run box29675_0_gram28_left_eq box29675_0_gram28_right_eq box29675_0_gram29_checked box29675_0_gram32_checked

private theorem box29675_0_gram35_run : box29675_0_gram27_right.bind (run row29675Orientation.signs 0 0x0) = box29675_0_gram27_right :=
  run_from_zero row29675Orientation.signs 0 box29675_0_gram27_right

private def box29675_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram27_right 0 0 0 8 (122925278984088) false).map Grid.toRows)
private def box29675_0_gram35_left : Option (Grid 12) := box29675_0_gram35_leftRows.map Grid.ofRows
private theorem box29675_0_gram35_left_eq : splitChild? row29675Orientation.signs box29675_0_gram27_right 0 0 0 8 (122925278984088) false = box29675_0_gram35_left := by decide +kernel

private def box29675_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram27_right 0 0 0 8 (122925278984088) true).map Grid.toRows)
private def box29675_0_gram35_right : Option (Grid 12) := box29675_0_gram35_rightRows.map Grid.ofRows
private theorem box29675_0_gram35_right_eq : splitChild? row29675Orientation.signs box29675_0_gram27_right 0 0 0 8 (122925278984088) true = box29675_0_gram35_right := by decide +kernel

private def box29675_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram35_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310))).map Grid.toRows)
private def box29675_0_gram36_run0 : Option (Grid 12) := box29675_0_gram36_run0Rows.map Grid.ofRows
private theorem box29675_0_gram36_run0_eq : (box29675_0_gram35_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310)) = box29675_0_gram36_run0 := by decide +kernel

private theorem box29675_0_gram36_run : box29675_0_gram35_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310) = box29675_0_gram36_run0 :=
  box29675_0_gram36_run0_eq

def box29675_0_gram36 : Tree 12 := .close 9 0xa480a870a4708740a094a893908340818310
private theorem box29675_0_gram36_checked : box29675_0_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram36_run (by decide +kernel)

private def box29675_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram35_right.bind (run row29675Orientation.signs 3 0x4350a5405081))).map Grid.toRows)
private def box29675_0_gram37_run0 : Option (Grid 12) := box29675_0_gram37_run0Rows.map Grid.ofRows
private theorem box29675_0_gram37_run0_eq : (box29675_0_gram35_right.bind (run row29675Orientation.signs 3 0x4350a5405081)) = box29675_0_gram37_run0 := by decide +kernel

private theorem box29675_0_gram37_run : box29675_0_gram35_right.bind (run row29675Orientation.signs 3 0x4350a5405081) = box29675_0_gram37_run0 :=
  box29675_0_gram37_run0_eq

private def box29675_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram37_run0 0 0 1 8 (-67201345847155) false).map Grid.toRows)
private def box29675_0_gram37_left : Option (Grid 12) := box29675_0_gram37_leftRows.map Grid.ofRows
private theorem box29675_0_gram37_left_eq : splitChild? row29675Orientation.signs box29675_0_gram37_run0 0 0 1 8 (-67201345847155) false = box29675_0_gram37_left := by decide +kernel

private def box29675_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram37_run0 0 0 1 8 (-67201345847155) true).map Grid.toRows)
private def box29675_0_gram37_right : Option (Grid 12) := box29675_0_gram37_rightRows.map Grid.ofRows
private theorem box29675_0_gram37_right_eq : splitChild? row29675Orientation.signs box29675_0_gram37_run0 0 0 1 8 (-67201345847155) true = box29675_0_gram37_right := by decide +kernel

private def box29675_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram37_left.bind (run row29675Orientation.signs 18 0x90a4b754a470ba407540b485b094a8414031a150b895b485b89195815481438150818310))).map Grid.toRows)
private def box29675_0_gram38_run0 : Option (Grid 12) := box29675_0_gram38_run0Rows.map Grid.ofRows
private theorem box29675_0_gram38_run0_eq : (box29675_0_gram37_left.bind (run row29675Orientation.signs 18 0x90a4b754a470ba407540b485b094a8414031a150b895b485b89195815481438150818310)) = box29675_0_gram38_run0 := by decide +kernel

private theorem box29675_0_gram38_run : box29675_0_gram37_left.bind (run row29675Orientation.signs 18 0x90a4b754a470ba407540b485b094a8414031a150b895b485b89195815481438150818310) = box29675_0_gram38_run0 :=
  box29675_0_gram38_run0_eq

private def box29675_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram38_run0 0 0 0 8 (128727567559899) false).map Grid.toRows)
private def box29675_0_gram38_left : Option (Grid 12) := box29675_0_gram38_leftRows.map Grid.ofRows
private theorem box29675_0_gram38_left_eq : splitChild? row29675Orientation.signs box29675_0_gram38_run0 0 0 0 8 (128727567559899) false = box29675_0_gram38_left := by decide +kernel

private def box29675_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram38_run0 0 0 0 8 (128727567559899) true).map Grid.toRows)
private def box29675_0_gram38_right : Option (Grid 12) := box29675_0_gram38_rightRows.map Grid.ofRows
private theorem box29675_0_gram38_right_eq : splitChild? row29675Orientation.signs box29675_0_gram38_run0 0 0 0 8 (128727567559899) true = box29675_0_gram38_right := by decide +kernel

private def box29675_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram38_left.bind (run row29675Orientation.signs 21 0x50b750a7a5b6b7a6b0a4b0947584a08487a3a89390836572735265325381408176803280a84087408310))).map Grid.toRows)
private def box29675_0_gram39_run0 : Option (Grid 12) := box29675_0_gram39_run0Rows.map Grid.ofRows
private theorem box29675_0_gram39_run0_eq : (box29675_0_gram38_left.bind (run row29675Orientation.signs 21 0x50b750a7a5b6b7a6b0a4b0947584a08487a3a89390836572735265325381408176803280a84087408310)) = box29675_0_gram39_run0 := by decide +kernel

private theorem box29675_0_gram39_run : box29675_0_gram38_left.bind (run row29675Orientation.signs 21 0x50b750a7a5b6b7a6b0a4b0947584a08487a3a89390836572735265325381408176803280a84087408310) = box29675_0_gram39_run0 :=
  box29675_0_gram39_run0_eq

def box29675_0_gram39 : Tree 12 := .close 21 0x50b750a7a5b6b7a6b0a4b0947584a08487a3a89390836572735265325381408176803280a84087408310
private theorem box29675_0_gram39_checked : box29675_0_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram39_run (by decide +kernel)

private def box29675_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram38_right.bind (run row29675Orientation.signs 32 0x81b5b8a5b1a5b17571a4ba94a184a854a891a84175a0a450a540a8b9a5b6b7a6a9b5ba946572a9417680a470a150ba408740a5407540a5b9b185b094a9414031a470a150a5407082653243815081328087408310))).map Grid.toRows)
private def box29675_0_gram40_run0 : Option (Grid 12) := box29675_0_gram40_run0Rows.map Grid.ofRows
private theorem box29675_0_gram40_run0_eq : (box29675_0_gram38_right.bind (run row29675Orientation.signs 32 0x81b5b8a5b1a5b17571a4ba94a184a854a891a84175a0a450a540a8b9a5b6b7a6a9b5ba946572a9417680a470a150ba408740a5407540a5b9b185b094a9414031a470a150a5407082653243815081328087408310)) = box29675_0_gram40_run0 := by decide +kernel

private def box29675_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram40_run0.bind (run row29675Orientation.signs 10 0x81b5b8a5b1a5b17571a4ba94a184a854a891a841))).map Grid.toRows)
private def box29675_0_gram40_run32 : Option (Grid 12) := box29675_0_gram40_run32Rows.map Grid.ofRows
private theorem box29675_0_gram40_run32_eq : (box29675_0_gram40_run0.bind (run row29675Orientation.signs 10 0x81b5b8a5b1a5b17571a4ba94a184a854a891a841)) = box29675_0_gram40_run32 := by decide +kernel

private theorem box29675_0_gram40_run : box29675_0_gram38_right.bind (run row29675Orientation.signs 42 0x81b5b8a5b1a5b17571a4ba94a184a854a891a84175a0a450a540a8b9a5b6b7a6a9b5ba946572a9417680a470a150ba408740a5407540a5b9b185b094a9414031a470a150a5407082653243815081328087408310) = box29675_0_gram40_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x81b5b8a5b1a5b17571a4ba94a184a854a891a84175a0a450a540a8b9a5b6b7a6a9b5ba946572a9417680a470a150ba408740a5407540a5b9b185b094a9414031a470a150a5407082653243815081328087408310 box29675_0_gram40_run0_eq (box29675_0_gram40_run32_eq)

def box29675_0_gram40 : Tree 12 := .close 42 0x81b5b8a5b1a5b17571a4ba94a184a854a891a84175a0a450a540a8b9a5b6b7a6a9b5ba946572a9417680a470a150ba408740a5407540a5b9b185b094a9414031a470a150a5407082653243815081328087408310
private theorem box29675_0_gram40_checked : box29675_0_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram40_run (by decide +kernel)

def box29675_0_gram38 : Tree 12 := .split 18 0x90a4b754a470ba407540b485b094a8414031a150b895b485b89195815481438150818310 0 8 (128727567559899) box29675_0_gram39 box29675_0_gram40
private theorem box29675_0_gram38_checked : box29675_0_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram38_run box29675_0_gram38_left_eq box29675_0_gram38_right_eq box29675_0_gram39_checked box29675_0_gram40_checked

private def box29675_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram37_right.bind (run row29675Orientation.signs 18 0xa480a870a4708740a0747082a4814081a841403187a0a185a893a0939083a85343818310))).map Grid.toRows)
private def box29675_0_gram41_run0 : Option (Grid 12) := box29675_0_gram41_run0Rows.map Grid.ofRows
private theorem box29675_0_gram41_run0_eq : (box29675_0_gram37_right.bind (run row29675Orientation.signs 18 0xa480a870a4708740a0747082a4814081a841403187a0a185a893a0939083a85343818310)) = box29675_0_gram41_run0 := by decide +kernel

private theorem box29675_0_gram41_run : box29675_0_gram37_right.bind (run row29675Orientation.signs 18 0xa480a870a4708740a0747082a4814081a841403187a0a185a893a0939083a85343818310) = box29675_0_gram41_run0 :=
  box29675_0_gram41_run0_eq

def box29675_0_gram41 : Tree 12 := .close 18 0xa480a870a4708740a0747082a4814081a841403187a0a185a893a0939083a85343818310
private theorem box29675_0_gram41_checked : box29675_0_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram37_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram41_run (by decide +kernel)

def box29675_0_gram37 : Tree 12 := .split 3 0x4350a5405081 1 8 (-67201345847155) box29675_0_gram38 box29675_0_gram41
private theorem box29675_0_gram37_checked : box29675_0_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram37_run box29675_0_gram37_left_eq box29675_0_gram37_right_eq box29675_0_gram38_checked box29675_0_gram41_checked

def box29675_0_gram35 : Tree 12 := .split 0 0x0 0 8 (122925278984088) box29675_0_gram36 box29675_0_gram37
private theorem box29675_0_gram35_checked : box29675_0_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram35_run box29675_0_gram35_left_eq box29675_0_gram35_right_eq box29675_0_gram36_checked box29675_0_gram37_checked

def box29675_0_gram27 : Tree 12 := .split 1 0x6082 1 8 (-73155953377515) box29675_0_gram28 box29675_0_gram35
private theorem box29675_0_gram27_checked : box29675_0_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram27_run box29675_0_gram27_left_eq box29675_0_gram27_right_eq box29675_0_gram28_checked box29675_0_gram35_checked

private def box29675_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram26_right.bind (run row29675Orientation.signs 3 0xa47070828740))).map Grid.toRows)
private def box29675_0_gram42_run0 : Option (Grid 12) := box29675_0_gram42_run0Rows.map Grid.ofRows
private theorem box29675_0_gram42_run0_eq : (box29675_0_gram26_right.bind (run row29675Orientation.signs 3 0xa47070828740)) = box29675_0_gram42_run0 := by decide +kernel

private theorem box29675_0_gram42_run : box29675_0_gram26_right.bind (run row29675Orientation.signs 3 0xa47070828740) = box29675_0_gram42_run0 :=
  box29675_0_gram42_run0_eq

private def box29675_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram42_run0 0 0 1 8 (-73155953377515) false).map Grid.toRows)
private def box29675_0_gram42_left : Option (Grid 12) := box29675_0_gram42_leftRows.map Grid.ofRows
private theorem box29675_0_gram42_left_eq : splitChild? row29675Orientation.signs box29675_0_gram42_run0 0 0 1 8 (-73155953377515) false = box29675_0_gram42_left := by decide +kernel

private def box29675_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram42_run0 0 0 1 8 (-73155953377515) true).map Grid.toRows)
private def box29675_0_gram42_right : Option (Grid 12) := box29675_0_gram42_rightRows.map Grid.ofRows
private theorem box29675_0_gram42_right_eq : splitChild? row29675Orientation.signs box29675_0_gram42_run0 0 0 1 8 (-73155953377515) true = box29675_0_gram42_right := by decide +kernel

private def box29675_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram42_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_0_gram43_run0 : Option (Grid 12) := box29675_0_gram43_run0Rows.map Grid.ofRows
private theorem box29675_0_gram43_run0_eq : (box29675_0_gram42_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_0_gram43_run0 := by decide +kernel

private theorem box29675_0_gram43_run : box29675_0_gram42_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_0_gram43_run0 :=
  box29675_0_gram43_run0_eq

def box29675_0_gram43 : Tree 12 := .close 1 0x8210
private theorem box29675_0_gram43_checked : box29675_0_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram43_run (by decide +kernel)

private def box29675_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram42_right.bind (run row29675Orientation.signs 32 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a2537540a5b9a9b5ba94ba40a540a5b9b094a491a9414031a470735043503250a150ba40a540754090a4b094a491534140314350a150a540b4859581548143815081))).map Grid.toRows)
private def box29675_0_gram44_run0 : Option (Grid 12) := box29675_0_gram44_run0Rows.map Grid.ofRows
private theorem box29675_0_gram44_run0_eq : (box29675_0_gram42_right.bind (run row29675Orientation.signs 32 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a2537540a5b9a9b5ba94ba40a540a5b9b094a491a9414031a470735043503250a150ba40a540754090a4b094a491534140314350a150a540b4859581548143815081)) = box29675_0_gram44_run0 := by decide +kernel

private def box29675_0_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram44_run0.bind (run row29675Orientation.signs 11 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a253))).map Grid.toRows)
private def box29675_0_gram44_run32 : Option (Grid 12) := box29675_0_gram44_run32Rows.map Grid.ofRows
private theorem box29675_0_gram44_run32_eq : (box29675_0_gram44_run0.bind (run row29675Orientation.signs 11 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a253)) = box29675_0_gram44_run32 := by decide +kernel

private theorem box29675_0_gram44_run : box29675_0_gram42_right.bind (run row29675Orientation.signs 43 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a2537540a5b9a9b5ba94ba40a540a5b9b094a491a9414031a470735043503250a150ba40a540754090a4b094a491534140314350a150a540b4859581548143815081) = box29675_0_gram44_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a2537540a5b9a9b5ba94ba40a540a5b9b094a491a9414031a470735043503250a150ba40a540754090a4b094a491534140314350a150a540b4859581548143815081 box29675_0_gram44_run0_eq (box29675_0_gram44_run32_eq)

def box29675_0_gram44 : Tree 12 := .close 43 0x52b6b2a5a275ba946572763275a0a5b9a9b5ba94a2537540a5b9a9b5ba94ba40a540a5b9b094a491a9414031a470735043503250a150ba40a540754090a4b094a491534140314350a150a540b4859581548143815081
private theorem box29675_0_gram44_checked : box29675_0_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram44_run (by decide +kernel)

def box29675_0_gram42 : Tree 12 := .split 3 0xa47070828740 1 8 (-73155953377515) box29675_0_gram43 box29675_0_gram44
private theorem box29675_0_gram42_checked : box29675_0_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram42_run box29675_0_gram42_left_eq box29675_0_gram42_right_eq box29675_0_gram43_checked box29675_0_gram44_checked

def box29675_0_gram26 : Tree 12 := .split 0 0x0 0 8 (134529856135711) box29675_0_gram27 box29675_0_gram42
private theorem box29675_0_gram26_checked : box29675_0_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram26_run box29675_0_gram26_left_eq box29675_0_gram26_right_eq box29675_0_gram27_checked box29675_0_gram42_checked

def box29675_0_gram18 : Tree 12 := .split 0 0x0 1 8 (-85065168438236) box29675_0_gram19 box29675_0_gram26
private theorem box29675_0_gram18_checked : box29675_0_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram18_run box29675_0_gram18_left_eq box29675_0_gram18_right_eq box29675_0_gram19_checked box29675_0_gram26_checked

private def box29675_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram17_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_0_gram45_run0 : Option (Grid 12) := box29675_0_gram45_run0Rows.map Grid.ofRows
private theorem box29675_0_gram45_run0_eq : (box29675_0_gram17_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_0_gram45_run0 := by decide +kernel

private theorem box29675_0_gram45_run : box29675_0_gram17_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_0_gram45_run0 :=
  box29675_0_gram45_run0_eq

def box29675_0_gram45 : Tree 12 := .close 1 0x8210
private theorem box29675_0_gram45_checked : box29675_0_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram45_run (by decide +kernel)

def box29675_0_gram17 : Tree 12 := .split 7 0xa541a174954175847184b8915481 0 8 (157739010438956) box29675_0_gram18 box29675_0_gram45
private theorem box29675_0_gram17_checked : box29675_0_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram17_run box29675_0_gram17_left_eq box29675_0_gram17_right_eq box29675_0_gram18_checked box29675_0_gram45_checked

private def box29675_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram16_right.bind (run row29675Orientation.signs 23 0xb48581548054b8915481b18581545481b8958154958154818154548181545481a574815454819541758481545481))).map Grid.toRows)
private def box29675_0_gram46_run0 : Option (Grid 12) := box29675_0_gram46_run0Rows.map Grid.ofRows
private theorem box29675_0_gram46_run0_eq : (box29675_0_gram16_right.bind (run row29675Orientation.signs 23 0xb48581548054b8915481b18581545481b8958154958154818154548181545481a574815454819541758481545481)) = box29675_0_gram46_run0 := by decide +kernel

private theorem box29675_0_gram46_run : box29675_0_gram16_right.bind (run row29675Orientation.signs 23 0xb48581548054b8915481b18581545481b8958154958154818154548181545481a574815454819541758481545481) = box29675_0_gram46_run0 :=
  box29675_0_gram46_run0_eq

private def box29675_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram46_run0 0 0 0 8 (147179212713122) false).map Grid.toRows)
private def box29675_0_gram46_left : Option (Grid 12) := box29675_0_gram46_leftRows.map Grid.ofRows
private theorem box29675_0_gram46_left_eq : splitChild? row29675Orientation.signs box29675_0_gram46_run0 0 0 0 8 (147179212713122) false = box29675_0_gram46_left := by decide +kernel

private def box29675_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram46_run0 0 0 0 8 (147179212713122) true).map Grid.toRows)
private def box29675_0_gram46_right : Option (Grid 12) := box29675_0_gram46_rightRows.map Grid.ofRows
private theorem box29675_0_gram46_right_eq : splitChild? row29675Orientation.signs box29675_0_gram46_run0 0 0 0 8 (147179212713122) true = box29675_0_gram46_right := by decide +kernel

private def box29675_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram46_left.bind (run row29675Orientation.signs 8 0xb485b891b185b8958154958154814381))).map Grid.toRows)
private def box29675_0_gram47_run0 : Option (Grid 12) := box29675_0_gram47_run0Rows.map Grid.ofRows
private theorem box29675_0_gram47_run0_eq : (box29675_0_gram46_left.bind (run row29675Orientation.signs 8 0xb485b891b185b8958154958154814381)) = box29675_0_gram47_run0 := by decide +kernel

private theorem box29675_0_gram47_run : box29675_0_gram46_left.bind (run row29675Orientation.signs 8 0xb485b891b185b8958154958154814381) = box29675_0_gram47_run0 :=
  box29675_0_gram47_run0_eq

private def box29675_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram47_run0 0 0 0 8 (129249957272794) false).map Grid.toRows)
private def box29675_0_gram47_left : Option (Grid 12) := box29675_0_gram47_leftRows.map Grid.ofRows
private theorem box29675_0_gram47_left_eq : splitChild? row29675Orientation.signs box29675_0_gram47_run0 0 0 0 8 (129249957272794) false = box29675_0_gram47_left := by decide +kernel

private def box29675_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_0_gram47_run0 0 0 0 8 (129249957272794) true).map Grid.toRows)
private def box29675_0_gram47_right : Option (Grid 12) := box29675_0_gram47_rightRows.map Grid.ofRows
private theorem box29675_0_gram47_right_eq : splitChild? row29675Orientation.signs box29675_0_gram47_run0 0 0 0 8 (129249957272794) true = box29675_0_gram47_right := by decide +kernel

private def box29675_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram47_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310))).map Grid.toRows)
private def box29675_0_gram48_run0 : Option (Grid 12) := box29675_0_gram48_run0Rows.map Grid.ofRows
private theorem box29675_0_gram48_run0_eq : (box29675_0_gram47_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310)) = box29675_0_gram48_run0 := by decide +kernel

private theorem box29675_0_gram48_run : box29675_0_gram47_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310) = box29675_0_gram48_run0 :=
  box29675_0_gram48_run0_eq

def box29675_0_gram48 : Tree 12 := .close 9 0xa480a870a4708740a094a893908340818310
private theorem box29675_0_gram48_checked : box29675_0_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_0_gram48_run (by decide +kernel)

private def box29675_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram47_right.bind (run row29675Orientation.signs 32 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40a940a540b0a7a5b6b7a690a4b09465727632a470b7507350ba40754090a4b094b75465324031a47043503250754090a453414031a47043507584708250818740))).map Grid.toRows)
private def box29675_0_gram49_run0 : Option (Grid 12) := box29675_0_gram49_run0Rows.map Grid.ofRows
private theorem box29675_0_gram49_run0_eq : (box29675_0_gram47_right.bind (run row29675Orientation.signs 32 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40a940a540b0a7a5b6b7a690a4b09465727632a470b7507350ba40754090a4b094b75465324031a47043503250754090a453414031a47043507584708250818740)) = box29675_0_gram49_run0 := by decide +kernel

private def box29675_0_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram49_run0.bind (run row29675Orientation.signs 23 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40))).map Grid.toRows)
private def box29675_0_gram49_run32 : Option (Grid 12) := box29675_0_gram49_run32Rows.map Grid.ofRows
private theorem box29675_0_gram49_run32_eq : (box29675_0_gram49_run0.bind (run row29675Orientation.signs 23 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40)) = box29675_0_gram49_run32 := by decide +kernel

private theorem box29675_0_gram49_run : box29675_0_gram47_right.bind (run row29675Orientation.signs 55 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40a940a540b0a7a5b6b7a690a4b09465727632a470b7507350ba40754090a4b094b75465324031a47043503250754090a453414031a47043507584708250818740) = box29675_0_gram49_run32 :=
  run_from_eq row29675Orientation.signs 32 23 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40a940a540b0a7a5b6b7a690a4b09465727632a470b7507350ba40754090a4b094b75465324031a47043503250754090a453414031a47043507584708250818740 box29675_0_gram49_run0_eq (box29675_0_gram49_run32_eq)

def box29675_0_gram49 : Tree 12 := .close 55 0xa470a450a5b950b7a9b5b075b0a4ba94b094a09375a0b750b450a450a5b9a9b5a9b490b4b0a4b094b470b450ba40a940a540b0a7a5b6b7a690a4b09465727632a470b7507350ba40754090a4b094b75465324031a47043503250754090a453414031a47043507584708250818740
private theorem box29675_0_gram49_checked : box29675_0_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram49_run (by decide +kernel)

def box29675_0_gram47 : Tree 12 := .split 8 0xb485b891b185b8958154958154814381 0 8 (129249957272794) box29675_0_gram48 box29675_0_gram49
private theorem box29675_0_gram47_checked : box29675_0_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box29675_0_gram47_run box29675_0_gram47_left_eq box29675_0_gram47_right_eq box29675_0_gram48_checked box29675_0_gram49_checked

private def box29675_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_0_gram46_right.bind (run row29675Orientation.signs 24 0xa0b550b4b0a4ba94b09494a1a981a841b4a0a570a470b450a150ba40a5407540a810a510b09470829081508140818740))).map Grid.toRows)
private def box29675_0_gram50_run0 : Option (Grid 12) := box29675_0_gram50_run0Rows.map Grid.ofRows
private theorem box29675_0_gram50_run0_eq : (box29675_0_gram46_right.bind (run row29675Orientation.signs 24 0xa0b550b4b0a4ba94b09494a1a981a841b4a0a570a470b450a150ba40a5407540a810a510b09470829081508140818740)) = box29675_0_gram50_run0 := by decide +kernel

private theorem box29675_0_gram50_run : box29675_0_gram46_right.bind (run row29675Orientation.signs 24 0xa0b550b4b0a4ba94b09494a1a981a841b4a0a570a470b450a150ba40a5407540a810a510b09470829081508140818740) = box29675_0_gram50_run0 :=
  box29675_0_gram50_run0_eq

def box29675_0_gram50 : Tree 12 := .close 24 0xa0b550b4b0a4ba94b09494a1a981a841b4a0a570a470b450a150ba40a5407540a810a510b09470829081508140818740
private theorem box29675_0_gram50_checked : box29675_0_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_0_gram50_run (by decide +kernel)

def box29675_0_gram46 : Tree 12 := .split 23 0xb48581548054b8915481b18581545481b8958154958154818154548181545481a574815454819541758481545481 0 8 (147179212713122) box29675_0_gram47 box29675_0_gram50
private theorem box29675_0_gram46_checked : box29675_0_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram46_run box29675_0_gram46_left_eq box29675_0_gram46_right_eq box29675_0_gram47_checked box29675_0_gram50_checked

def box29675_0_gram16 : Tree 12 := .split 1 0x8740 1 8 (-61246738316794) box29675_0_gram17 box29675_0_gram46
private theorem box29675_0_gram16_checked : box29675_0_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram16_run box29675_0_gram16_left_eq box29675_0_gram16_right_eq box29675_0_gram17_checked box29675_0_gram46_checked

def box29675_0_gram6 : Tree 12 := .split 0 0x0 0 8 (111320701832466) box29675_0_gram7 box29675_0_gram16
theorem box29675_0_gram6_checked : box29675_0_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_0_gram6_run box29675_0_gram6_left_eq box29675_0_gram6_right_eq box29675_0_gram7_checked box29675_0_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

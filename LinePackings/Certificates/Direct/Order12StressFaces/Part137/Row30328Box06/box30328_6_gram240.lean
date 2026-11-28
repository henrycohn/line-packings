module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram239_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_6_gram240_run0 : Option (Grid 12) := box30328_6_gram240_run0Rows.map Grid.ofRows
private theorem box30328_6_gram240_run0_eq : (box30328_6_gram239_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_6_gram240_run0 := by decide +kernel

private theorem box30328_6_gram240_run : box30328_6_gram239_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_6_gram240_run0 :=
  box30328_6_gram240_run0_eq

private def box30328_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram240_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram240_left : Option (Grid 12) := box30328_6_gram240_leftRows.map Grid.ofRows
private theorem box30328_6_gram240_left_eq : splitChild? row30328Orientation.signs box30328_6_gram240_run0 0 0 0 7 (134486167441727) false = box30328_6_gram240_left := by decide +kernel

private def box30328_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram240_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram240_right : Option (Grid 12) := box30328_6_gram240_rightRows.map Grid.ofRows
private theorem box30328_6_gram240_right_eq : splitChild? row30328Orientation.signs box30328_6_gram240_run0 0 0 0 7 (134486167441727) true = box30328_6_gram240_right := by decide +kernel

private def box30328_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram240_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a07120a072))).map Grid.toRows)
private def box30328_6_gram241_run0 : Option (Grid 12) := box30328_6_gram241_run0Rows.map Grid.ofRows
private theorem box30328_6_gram241_run0_eq : (box30328_6_gram240_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a07120a072)) = box30328_6_gram241_run0 := by decide +kernel

private theorem box30328_6_gram241_run : box30328_6_gram240_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07272a0a07272a07120a072) = box30328_6_gram241_run0 :=
  box30328_6_gram241_run0_eq

private def box30328_6_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram241_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram241_left : Option (Grid 12) := box30328_6_gram241_leftRows.map Grid.ofRows
private theorem box30328_6_gram241_left_eq : splitChild? row30328Orientation.signs box30328_6_gram241_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram241_left := by decide +kernel

private def box30328_6_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram241_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram241_right : Option (Grid 12) := box30328_6_gram241_rightRows.map Grid.ofRows
private theorem box30328_6_gram241_right_eq : splitChild? row30328Orientation.signs box30328_6_gram241_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram241_right := by decide +kernel

private def box30328_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram241_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_6_gram242_run0 : Option (Grid 12) := box30328_6_gram242_run0Rows.map Grid.ofRows
private theorem box30328_6_gram242_run0_eq : (box30328_6_gram241_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0)) = box30328_6_gram242_run0 := by decide +kernel

private theorem box30328_6_gram242_run : box30328_6_gram241_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0) = box30328_6_gram242_run0 :=
  box30328_6_gram242_run0_eq

private def box30328_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram242_run0 0 0 0 5 (122720377213218) false).map Grid.toRows)
private def box30328_6_gram242_left : Option (Grid 12) := box30328_6_gram242_leftRows.map Grid.ofRows
private theorem box30328_6_gram242_left_eq : splitChild? row30328Orientation.signs box30328_6_gram242_run0 0 0 0 5 (122720377213218) false = box30328_6_gram242_left := by decide +kernel

private def box30328_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram242_run0 0 0 0 5 (122720377213218) true).map Grid.toRows)
private def box30328_6_gram242_right : Option (Grid 12) := box30328_6_gram242_rightRows.map Grid.ofRows
private theorem box30328_6_gram242_right_eq : splitChild? row30328Orientation.signs box30328_6_gram242_run0 0 0 0 5 (122720377213218) true = box30328_6_gram242_right := by decide +kernel

private def box30328_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram242_left.bind (run row30328Orientation.signs 32 0x87538762725186b08650823071305320321053b7b375b073825380533150b3105310721053b7b3a571a5a372a17231726072b0525310b2107210321053a771a5b073b3a2a372a17231723270721071a5a17271203120b0522150))).map Grid.toRows)
private def box30328_6_gram243_run0 : Option (Grid 12) := box30328_6_gram243_run0Rows.map Grid.ofRows
private theorem box30328_6_gram243_run0_eq : (box30328_6_gram242_left.bind (run row30328Orientation.signs 32 0x87538762725186b08650823071305320321053b7b375b073825380533150b3105310721053b7b3a571a5a372a17231726072b0525310b2107210321053a771a5b073b3a2a372a17231723270721071a5a17271203120b0522150)) = box30328_6_gram243_run0 := by decide +kernel

private def box30328_6_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram243_run0.bind (run row30328Orientation.signs 13 0x87538762725186b08650823071305320321053b7b375b0738253))).map Grid.toRows)
private def box30328_6_gram243_run32 : Option (Grid 12) := box30328_6_gram243_run32Rows.map Grid.ofRows
private theorem box30328_6_gram243_run32_eq : (box30328_6_gram243_run0.bind (run row30328Orientation.signs 13 0x87538762725186b08650823071305320321053b7b375b0738253)) = box30328_6_gram243_run32 := by decide +kernel

private theorem box30328_6_gram243_run : box30328_6_gram242_left.bind (run row30328Orientation.signs 45 0x87538762725186b08650823071305320321053b7b375b073825380533150b3105310721053b7b3a571a5a372a17231726072b0525310b2107210321053a771a5b073b3a2a372a17231723270721071a5a17271203120b0522150) = box30328_6_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x87538762725186b08650823071305320321053b7b375b073825380533150b3105310721053b7b3a571a5a372a17231726072b0525310b2107210321053a771a5b073b3a2a372a17231723270721071a5a17271203120b0522150 box30328_6_gram243_run0_eq (box30328_6_gram243_run32_eq)

def box30328_6_gram243 : Tree 12 := .close 45 0x87538762725186b08650823071305320321053b7b375b073825380533150b3105310721053b7b3a571a5a372a17231726072b0525310b2107210321053a771a5b073b3a2a372a17231723270721071a5a17271203120b0522150
private theorem box30328_6_gram243_checked : box30328_6_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram243_run (by decide +kernel)

private def box30328_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram242_right.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073a372a172b052b271a051b3a072a0a0b571a5a372a172b052b271a05172a071a5b0a5b3a2a372a172a051327071a5a17272a071203120a0b571a5a172b0522150))).map Grid.toRows)
private def box30328_6_gram244_run0 : Option (Grid 12) := box30328_6_gram244_run0Rows.map Grid.ofRows
private theorem box30328_6_gram244_run0_eq : (box30328_6_gram242_right.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073a372a172b052b271a051b3a072a0a0b571a5a372a172b052b271a05172a071a5b0a5b3a2a372a172a051327071a5a17272a071203120a0b571a5a172b0522150)) = box30328_6_gram244_run0 := by decide +kernel

private def box30328_6_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram244_run0.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073))).map Grid.toRows)
private def box30328_6_gram244_run32 : Option (Grid 12) := box30328_6_gram244_run32Rows.map Grid.ofRows
private theorem box30328_6_gram244_run32_eq : (box30328_6_gram244_run0.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073)) = box30328_6_gram244_run32 := by decide +kernel

private def box30328_6_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram244_run32.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172))).map Grid.toRows)
private def box30328_6_gram244_run64 : Option (Grid 12) := box30328_6_gram244_run64Rows.map Grid.ofRows
private theorem box30328_6_gram244_run64_eq : (box30328_6_gram244_run32.bind (run row30328Orientation.signs 32 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172)) = box30328_6_gram244_run64 := by decide +kernel

private def box30328_6_gram244_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram244_run64.bind (run row30328Orientation.signs 5 0x63b882b6865031508253))).map Grid.toRows)
private def box30328_6_gram244_run96 : Option (Grid 12) := box30328_6_gram244_run96Rows.map Grid.ofRows
private theorem box30328_6_gram244_run96_eq : (box30328_6_gram244_run64.bind (run row30328Orientation.signs 5 0x63b882b6865031508253)) = box30328_6_gram244_run96 := by decide +kernel

private theorem box30328_6_gram244_run : box30328_6_gram242_right.bind (run row30328Orientation.signs 101 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073a372a172b052b271a051b3a072a0a0b571a5a372a172b052b271a05172a071a5b0a5b3a2a372a172a051327071a5a17272a071203120a0b571a5a172b0522150) = box30328_6_gram244_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073a372a172b052b271a051b3a072a0a0b571a5a372a172b052b271a05172a071a5b0a5b3a2a372a172a051327071a5a17272a071203120a0b571a5a172b0522150 box30328_6_gram244_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073 box30328_6_gram244_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172 box30328_6_gram244_run64_eq (box30328_6_gram244_run96_eq)))

private def box30328_6_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram244_run96 0 0 0 7 (122720377213218) false).map Grid.toRows)
private def box30328_6_gram244_left : Option (Grid 12) := box30328_6_gram244_leftRows.map Grid.ofRows
private theorem box30328_6_gram244_left_eq : splitChild? row30328Orientation.signs box30328_6_gram244_run96 0 0 0 7 (122720377213218) false = box30328_6_gram244_left := by decide +kernel

private def box30328_6_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram244_run96 0 0 0 7 (122720377213218) true).map Grid.toRows)
private def box30328_6_gram244_right : Option (Grid 12) := box30328_6_gram244_rightRows.map Grid.ofRows
private theorem box30328_6_gram244_right_eq : splitChild? row30328Orientation.signs box30328_6_gram244_run96 0 0 0 7 (122720377213218) true = box30328_6_gram244_right := by decide +kernel

private def box30328_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram244_left.bind (run row30328Orientation.signs 5 0x87628732763272103210))).map Grid.toRows)
private def box30328_6_gram245_run0 : Option (Grid 12) := box30328_6_gram245_run0Rows.map Grid.ofRows
private theorem box30328_6_gram245_run0_eq : (box30328_6_gram244_left.bind (run row30328Orientation.signs 5 0x87628732763272103210)) = box30328_6_gram245_run0 := by decide +kernel

private theorem box30328_6_gram245_run : box30328_6_gram244_left.bind (run row30328Orientation.signs 5 0x87628732763272103210) = box30328_6_gram245_run0 :=
  box30328_6_gram245_run0_eq

def box30328_6_gram245 : Tree 12 := .close 5 0x87628732763272103210
private theorem box30328_6_gram245_checked : box30328_6_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram244_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram245_run (by decide +kernel)

private def box30328_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram244_right.bind (run row30328Orientation.signs 5 0x87628732763272303210))).map Grid.toRows)
private def box30328_6_gram246_run0 : Option (Grid 12) := box30328_6_gram246_run0Rows.map Grid.ofRows
private theorem box30328_6_gram246_run0_eq : (box30328_6_gram244_right.bind (run row30328Orientation.signs 5 0x87628732763272303210)) = box30328_6_gram246_run0 := by decide +kernel

private theorem box30328_6_gram246_run : box30328_6_gram244_right.bind (run row30328Orientation.signs 5 0x87628732763272303210) = box30328_6_gram246_run0 :=
  box30328_6_gram246_run0_eq

def box30328_6_gram246 : Tree 12 := .close 5 0x87628732763272303210
private theorem box30328_6_gram246_checked : box30328_6_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram246_run (by decide +kernel)

def box30328_6_gram244 : Tree 12 := .split 101 0x63b882b68650315082538053607253107210321053b731b7b3a0823071303210a0b772b571a5b073a372a1723172b052a051a1b0b3a072a07130b2103210a0b571a5b073a372a1723172b052a051b3a072a0b2103210a0b571a5b073a372a1723172b052a051b3a072a032a0b210a0b571a5b073a372a172b052b271a051b3a072a03270a0b571a5b073a372a172b052b271a051b3a072a0a0b571a5a372a172b052b271a05172a071a5b0a5b3a2a372a172a051327071a5a17272a071203120a0b571a5a172b0522150 0 7 (122720377213218) box30328_6_gram245 box30328_6_gram246
private theorem box30328_6_gram244_checked : box30328_6_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram244_run box30328_6_gram244_left_eq box30328_6_gram244_right_eq box30328_6_gram245_checked box30328_6_gram246_checked

def box30328_6_gram242 : Tree 12 := .split 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0 0 5 (122720377213218) box30328_6_gram243 box30328_6_gram244
private theorem box30328_6_gram242_checked : box30328_6_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram241_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram242_run box30328_6_gram242_left_eq box30328_6_gram242_right_eq box30328_6_gram243_checked box30328_6_gram244_checked

private def box30328_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram241_right.bind (run row30328Orientation.signs 32 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5b275b052a051a8b0a6b071b0b3a072a0a3708650a120b210a0b7b0a780736072b052a051b210a8b765b7a1b7b3a7b0a787b571a5ba75a120))).map Grid.toRows)
private def box30328_6_gram247_run0 : Option (Grid 12) := box30328_6_gram247_run0Rows.map Grid.ofRows
private theorem box30328_6_gram247_run0_eq : (box30328_6_gram241_right.bind (run row30328Orientation.signs 32 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5b275b052a051a8b0a6b071b0b3a072a0a3708650a120b210a0b7b0a780736072b052a051b210a8b765b7a1b7b3a7b0a787b571a5ba75a120)) = box30328_6_gram247_run0 := by decide +kernel

private def box30328_6_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram247_run0.bind (run row30328Orientation.signs 17 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7))).map Grid.toRows)
private def box30328_6_gram247_run32 : Option (Grid 12) := box30328_6_gram247_run32Rows.map Grid.ofRows
private theorem box30328_6_gram247_run32_eq : (box30328_6_gram247_run0.bind (run row30328Orientation.signs 17 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7)) = box30328_6_gram247_run32 := by decide +kernel

private theorem box30328_6_gram247_run : box30328_6_gram241_right.bind (run row30328Orientation.signs 49 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5b275b052a051a8b0a6b071b0b3a072a0a3708650a120b210a0b7b0a780736072b052a051b210a8b765b7a1b7b3a7b0a787b571a5ba75a120) = box30328_6_gram247_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5b275b052a051a8b0a6b071b0b3a072a0a3708650a120b210a0b7b0a780736072b052a051b210a8b765b7a1b7b3a7b0a787b571a5ba75a120 box30328_6_gram247_run0_eq (box30328_6_gram247_run32_eq)

def box30328_6_gram247 : Tree 12 := .close 49 0x6085607565838653805365726372607286a072a032a0531063b8a3b753b731b7a0b7a2b572b5b1a571a5b275b052a051a8b0a6b071b0b3a072a0a3708650a120b210a0b7b0a780736072b052a051b210a8b765b7a1b7b3a7b0a787b571a5ba75a120
private theorem box30328_6_gram247_checked : box30328_6_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram247_run (by decide +kernel)

def box30328_6_gram241 : Tree 12 := .split 12 0xa07272a0a07272a0a07272a0a07272a0a07272a07120a072 5 7 (-137124678549732) box30328_6_gram242 box30328_6_gram247
private theorem box30328_6_gram241_checked : box30328_6_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram241_run box30328_6_gram241_left_eq box30328_6_gram241_right_eq box30328_6_gram242_checked box30328_6_gram247_checked

private def box30328_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram240_right.bind (run row30328Orientation.signs 32 0x53a7a372a072607272a032a06572a372a07272a032a0a07272a0a372a07272a032a0a372a07272a03270a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_6_gram248_run0 : Option (Grid 12) := box30328_6_gram248_run0Rows.map Grid.ofRows
private theorem box30328_6_gram248_run0_eq : (box30328_6_gram240_right.bind (run row30328Orientation.signs 32 0x53a7a372a072607272a032a06572a372a07272a032a0a07272a0a372a07272a032a0a372a07272a03270a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230)) = box30328_6_gram248_run0 := by decide +kernel

private def box30328_6_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram248_run0.bind (run row30328Orientation.signs 4 0x53a7a372a0726072))).map Grid.toRows)
private def box30328_6_gram248_run32 : Option (Grid 12) := box30328_6_gram248_run32Rows.map Grid.ofRows
private theorem box30328_6_gram248_run32_eq : (box30328_6_gram248_run0.bind (run row30328Orientation.signs 4 0x53a7a372a0726072)) = box30328_6_gram248_run32 := by decide +kernel

private theorem box30328_6_gram248_run : box30328_6_gram240_right.bind (run row30328Orientation.signs 36 0x53a7a372a072607272a032a06572a372a07272a032a0a07272a0a372a07272a032a0a372a07272a03270a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230) = box30328_6_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x53a7a372a072607272a032a06572a372a07272a032a0a07272a0a372a07272a032a0a372a07272a03270a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230 box30328_6_gram248_run0_eq (box30328_6_gram248_run32_eq)

private def box30328_6_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram248_run32 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram248_left : Option (Grid 12) := box30328_6_gram248_leftRows.map Grid.ofRows
private theorem box30328_6_gram248_left_eq : splitChild? row30328Orientation.signs box30328_6_gram248_run32 0 0 5 7 (-137124678549732) false = box30328_6_gram248_left := by decide +kernel

private def box30328_6_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram248_run32 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram248_right : Option (Grid 12) := box30328_6_gram248_rightRows.map Grid.ofRows
private theorem box30328_6_gram248_right_eq : splitChild? row30328Orientation.signs box30328_6_gram248_run32 0 0 5 7 (-137124678549732) true = box30328_6_gram248_right := by decide +kernel

private def box30328_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram248_left.bind (run row30328Orientation.signs 24 0x763063b88653b3a063706520532063b853b76073b0526052b3a06370b21063b8b073b3a2b0528650b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_6_gram249_run0 : Option (Grid 12) := box30328_6_gram249_run0Rows.map Grid.ofRows
private theorem box30328_6_gram249_run0_eq : (box30328_6_gram248_left.bind (run row30328Orientation.signs 24 0x763063b88653b3a063706520532063b853b76073b0526052b3a06370b21063b8b073b3a2b0528650b2a7b2a5ba756572)) = box30328_6_gram249_run0 := by decide +kernel

private theorem box30328_6_gram249_run : box30328_6_gram248_left.bind (run row30328Orientation.signs 24 0x763063b88653b3a063706520532063b853b76073b0526052b3a06370b21063b8b073b3a2b0528650b2a7b2a5ba756572) = box30328_6_gram249_run0 :=
  box30328_6_gram249_run0_eq

def box30328_6_gram249 : Tree 12 := .close 24 0x763063b88653b3a063706520532063b853b76073b0526052b3a06370b21063b8b073b3a2b0528650b2a7b2a5ba756572
private theorem box30328_6_gram249_checked : box30328_6_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram249_run (by decide +kernel)

private def box30328_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram248_right.bind (run row30328Orientation.signs 27 0x70636372607272607620321063b8b3a5867360736372315232a0532063b8a3b753b7b3a787b5b3a5ba75a372a07272a032a086505320))).map Grid.toRows)
private def box30328_6_gram250_run0 : Option (Grid 12) := box30328_6_gram250_run0Rows.map Grid.ofRows
private theorem box30328_6_gram250_run0_eq : (box30328_6_gram248_right.bind (run row30328Orientation.signs 27 0x70636372607272607620321063b8b3a5867360736372315232a0532063b8a3b753b7b3a787b5b3a5ba75a372a07272a032a086505320)) = box30328_6_gram250_run0 := by decide +kernel

private theorem box30328_6_gram250_run : box30328_6_gram248_right.bind (run row30328Orientation.signs 27 0x70636372607272607620321063b8b3a5867360736372315232a0532063b8a3b753b7b3a787b5b3a5ba75a372a07272a032a086505320) = box30328_6_gram250_run0 :=
  box30328_6_gram250_run0_eq

def box30328_6_gram250 : Tree 12 := .close 27 0x70636372607272607620321063b8b3a5867360736372315232a0532063b8a3b753b7b3a787b5b3a5ba75a372a07272a032a086505320
private theorem box30328_6_gram250_checked : box30328_6_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram250_run (by decide +kernel)

def box30328_6_gram248 : Tree 12 := .split 36 0x53a7a372a072607272a032a06572a372a07272a032a0a07272a0a372a07272a032a0a372a07272a03270a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230 5 7 (-137124678549732) box30328_6_gram249 box30328_6_gram250
private theorem box30328_6_gram248_checked : box30328_6_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram248_run box30328_6_gram248_left_eq box30328_6_gram248_right_eq box30328_6_gram249_checked box30328_6_gram250_checked

def box30328_6_gram240 : Tree 12 := .split 2 0x31202150 0 7 (134486167441727) box30328_6_gram241 box30328_6_gram248
theorem box30328_6_gram240_checked : box30328_6_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram240_run box30328_6_gram240_left_eq box30328_6_gram240_right_eq box30328_6_gram241_checked box30328_6_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

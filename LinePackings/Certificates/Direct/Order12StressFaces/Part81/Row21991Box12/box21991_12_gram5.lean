module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.Bounds

/-! # Gram checks for row 21991 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102180))).map Grid.toRows)
private def box21991_12_gram5_run0 : Option (Grid 12) := box21991_12_gram5_run0Rows.map Grid.ofRows
private theorem box21991_12_gram5_run0_eq : (box21991_12_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102180)) = box21991_12_gram5_run0 := by decide +kernel

private theorem box21991_12_gram5_run : box21991_12_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102180) = box21991_12_gram5_run0 :=
  box21991_12_gram5_run0_eq

private def box21991_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_run0 0 0 0 7 (172193280284163) false).map Grid.toRows)
private def box21991_12_gram5_left : Option (Grid 12) := box21991_12_gram5_leftRows.map Grid.ofRows
private theorem box21991_12_gram5_left_eq : splitChild? row21991Orientation.signs box21991_12_gram5_run0 0 0 0 7 (172193280284163) false = box21991_12_gram5_left := by decide +kernel

private def box21991_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_run0 0 0 0 7 (172193280284163) true).map Grid.toRows)
private def box21991_12_gram5_right : Option (Grid 12) := box21991_12_gram5_rightRows.map Grid.ofRows
private theorem box21991_12_gram5_right_eq : splitChild? row21991Orientation.signs box21991_12_gram5_run0 0 0 0 7 (172193280284163) true = box21991_12_gram5_right := by decide +kernel

private theorem box21991_12_gram6_run : box21991_12_gram5_left.bind (run row21991Orientation.signs 0 0x0) = box21991_12_gram5_left :=
  run_from_zero row21991Orientation.signs 0 box21991_12_gram5_left

private def box21991_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_left 0 0 0 8 (118163599958912) false).map Grid.toRows)
private def box21991_12_gram6_left : Option (Grid 12) := box21991_12_gram6_leftRows.map Grid.ofRows
private theorem box21991_12_gram6_left_eq : splitChild? row21991Orientation.signs box21991_12_gram5_left 0 0 0 8 (118163599958912) false = box21991_12_gram6_left := by decide +kernel

private def box21991_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_left 0 0 0 8 (118163599958912) true).map Grid.toRows)
private def box21991_12_gram6_right : Option (Grid 12) := box21991_12_gram6_rightRows.map Grid.ofRows
private theorem box21991_12_gram6_right_eq : splitChild? row21991Orientation.signs box21991_12_gram5_left 0 0 0 8 (118163599958912) true = box21991_12_gram6_right := by decide +kernel

private def box21991_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210))).map Grid.toRows)
private def box21991_12_gram7_run0 : Option (Grid 12) := box21991_12_gram7_run0Rows.map Grid.ofRows
private theorem box21991_12_gram7_run0_eq : (box21991_12_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210)) = box21991_12_gram7_run0 := by decide +kernel

private theorem box21991_12_gram7_run : box21991_12_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210) = box21991_12_gram7_run0 :=
  box21991_12_gram7_run0_eq

def box21991_12_gram7 : Tree 12 := .close 3 0x502121808210
private theorem box21991_12_gram7_checked : box21991_12_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram7_run (by decide +kernel)

private def box21991_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram6_right.bind (run row21991Orientation.signs 32 0xa09690a4a094a064a6909460a6406072769097b89083764274814281984071208210429692a39083a253215394a09460984053103210a0879083508140817480218098408130))).map Grid.toRows)
private def box21991_12_gram8_run0 : Option (Grid 12) := box21991_12_gram8_run0Rows.map Grid.ofRows
private theorem box21991_12_gram8_run0_eq : (box21991_12_gram6_right.bind (run row21991Orientation.signs 32 0xa09690a4a094a064a6909460a6406072769097b89083764274814281984071208210429692a39083a253215394a09460984053103210a0879083508140817480218098408130)) = box21991_12_gram8_run0 := by decide +kernel

private def box21991_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram8_run0.bind (run row21991Orientation.signs 3 0xa09690a4a094))).map Grid.toRows)
private def box21991_12_gram8_run32 : Option (Grid 12) := box21991_12_gram8_run32Rows.map Grid.ofRows
private theorem box21991_12_gram8_run32_eq : (box21991_12_gram8_run0.bind (run row21991Orientation.signs 3 0xa09690a4a094)) = box21991_12_gram8_run32 := by decide +kernel

private theorem box21991_12_gram8_run : box21991_12_gram6_right.bind (run row21991Orientation.signs 35 0xa09690a4a094a064a6909460a6406072769097b89083764274814281984071208210429692a39083a253215394a09460984053103210a0879083508140817480218098408130) = box21991_12_gram8_run32 :=
  run_from_eq row21991Orientation.signs 32 3 0xa09690a4a094a064a6909460a6406072769097b89083764274814281984071208210429692a39083a253215394a09460984053103210a0879083508140817480218098408130 box21991_12_gram8_run0_eq (box21991_12_gram8_run32_eq)

def box21991_12_gram8 : Tree 12 := .close 35 0xa09690a4a094a064a6909460a6406072769097b89083764274814281984071208210429692a39083a253215394a09460984053103210a0879083508140817480218098408130
private theorem box21991_12_gram8_checked : box21991_12_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram8_run (by decide +kernel)

def box21991_12_gram6 : Tree 12 := .split 0 0x0 0 8 (118163599958912) box21991_12_gram7 box21991_12_gram8
private theorem box21991_12_gram6_checked : box21991_12_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram6_run box21991_12_gram6_left_eq box21991_12_gram6_right_eq box21991_12_gram7_checked box21991_12_gram8_checked

private theorem box21991_12_gram9_run : box21991_12_gram5_right.bind (run row21991Orientation.signs 0 0x0) = box21991_12_gram5_right :=
  run_from_zero row21991Orientation.signs 0 box21991_12_gram5_right

private def box21991_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_right 0 0 0 8 (118163599958912) false).map Grid.toRows)
private def box21991_12_gram9_left : Option (Grid 12) := box21991_12_gram9_leftRows.map Grid.ofRows
private theorem box21991_12_gram9_left_eq : splitChild? row21991Orientation.signs box21991_12_gram5_right 0 0 0 8 (118163599958912) false = box21991_12_gram9_left := by decide +kernel

private def box21991_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram5_right 0 0 0 8 (118163599958912) true).map Grid.toRows)
private def box21991_12_gram9_right : Option (Grid 12) := box21991_12_gram9_rightRows.map Grid.ofRows
private theorem box21991_12_gram9_right_eq : splitChild? row21991Orientation.signs box21991_12_gram5_right 0 0 0 8 (118163599958912) true = box21991_12_gram9_right := by decide +kernel

private def box21991_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram9_left.bind (run row21991Orientation.signs 3 0x502121808210))).map Grid.toRows)
private def box21991_12_gram10_run0 : Option (Grid 12) := box21991_12_gram10_run0Rows.map Grid.ofRows
private theorem box21991_12_gram10_run0_eq : (box21991_12_gram9_left.bind (run row21991Orientation.signs 3 0x502121808210)) = box21991_12_gram10_run0 := by decide +kernel

private theorem box21991_12_gram10_run : box21991_12_gram9_left.bind (run row21991Orientation.signs 3 0x502121808210) = box21991_12_gram10_run0 :=
  box21991_12_gram10_run0_eq

def box21991_12_gram10 : Tree 12 := .close 3 0x502121808210
private theorem box21991_12_gram10_checked : box21991_12_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram10_run (by decide +kernel)

private def box21991_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram9_right.bind (run row21991Orientation.signs 32 0x90839840946092a39083a25398403210215394a094603210908321539840321090832153946098403210908321535310321097b8a087b08350814081218098408130))).map Grid.toRows)
private def box21991_12_gram11_run0 : Option (Grid 12) := box21991_12_gram11_run0Rows.map Grid.ofRows
private theorem box21991_12_gram11_run0_eq : (box21991_12_gram9_right.bind (run row21991Orientation.signs 32 0x90839840946092a39083a25398403210215394a094603210908321539840321090832153946098403210908321535310321097b8a087b08350814081218098408130)) = box21991_12_gram11_run0 := by decide +kernel

private def box21991_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram11_run0.bind (run row21991Orientation.signs 1 0x9083))).map Grid.toRows)
private def box21991_12_gram11_run32 : Option (Grid 12) := box21991_12_gram11_run32Rows.map Grid.ofRows
private theorem box21991_12_gram11_run32_eq : (box21991_12_gram11_run0.bind (run row21991Orientation.signs 1 0x9083)) = box21991_12_gram11_run32 := by decide +kernel

private theorem box21991_12_gram11_run : box21991_12_gram9_right.bind (run row21991Orientation.signs 33 0x90839840946092a39083a25398403210215394a094603210908321539840321090832153946098403210908321535310321097b8a087b08350814081218098408130) = box21991_12_gram11_run32 :=
  run_from_eq row21991Orientation.signs 32 1 0x90839840946092a39083a25398403210215394a094603210908321539840321090832153946098403210908321535310321097b8a087b08350814081218098408130 box21991_12_gram11_run0_eq (box21991_12_gram11_run32_eq)

private def box21991_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram11_run32 0 0 0 7 (190576633059868) false).map Grid.toRows)
private def box21991_12_gram11_left : Option (Grid 12) := box21991_12_gram11_leftRows.map Grid.ofRows
private theorem box21991_12_gram11_left_eq : splitChild? row21991Orientation.signs box21991_12_gram11_run32 0 0 0 7 (190576633059868) false = box21991_12_gram11_left := by decide +kernel

private def box21991_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram11_run32 0 0 0 7 (190576633059868) true).map Grid.toRows)
private def box21991_12_gram11_right : Option (Grid 12) := box21991_12_gram11_rightRows.map Grid.ofRows
private theorem box21991_12_gram11_right_eq : splitChild? row21991Orientation.signs box21991_12_gram11_run32 0 0 0 7 (190576633059868) true = box21991_12_gram11_right := by decide +kernel

private def box21991_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram11_left.bind (run row21991Orientation.signs 26 0x8410409690a3a382607294a07690a960a640a240429640969083607294a0769098b7908397b09840b087a087428194a082709460))).map Grid.toRows)
private def box21991_12_gram12_run0 : Option (Grid 12) := box21991_12_gram12_run0Rows.map Grid.ofRows
private theorem box21991_12_gram12_run0_eq : (box21991_12_gram11_left.bind (run row21991Orientation.signs 26 0x8410409690a3a382607294a07690a960a640a240429640969083607294a0769098b7908397b09840b087a087428194a082709460)) = box21991_12_gram12_run0 := by decide +kernel

private theorem box21991_12_gram12_run : box21991_12_gram11_left.bind (run row21991Orientation.signs 26 0x8410409690a3a382607294a07690a960a640a240429640969083607294a0769098b7908397b09840b087a087428194a082709460) = box21991_12_gram12_run0 :=
  box21991_12_gram12_run0_eq

def box21991_12_gram12 : Tree 12 := .close 26 0x8410409690a3a382607294a07690a960a640a240429640969083607294a0769098b7908397b09840b087a087428194a082709460
private theorem box21991_12_gram12_checked : box21991_12_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram12_run (by decide +kernel)

private def box21991_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram11_right.bind (run row21991Orientation.signs 29 0x73b84296b37592a3a253a3b873b8b387b37594a0a69073b898b7a097b375908397b073b898b7b097b37597b073b8b087a087b375428173808270))).map Grid.toRows)
private def box21991_12_gram13_run0 : Option (Grid 12) := box21991_12_gram13_run0Rows.map Grid.ofRows
private theorem box21991_12_gram13_run0_eq : (box21991_12_gram11_right.bind (run row21991Orientation.signs 29 0x73b84296b37592a3a253a3b873b8b387b37594a0a69073b898b7a097b375908397b073b898b7b097b37597b073b8b087a087b375428173808270)) = box21991_12_gram13_run0 := by decide +kernel

private theorem box21991_12_gram13_run : box21991_12_gram11_right.bind (run row21991Orientation.signs 29 0x73b84296b37592a3a253a3b873b8b387b37594a0a69073b898b7a097b375908397b073b898b7b097b37597b073b8b087a087b375428173808270) = box21991_12_gram13_run0 :=
  box21991_12_gram13_run0_eq

private def box21991_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram13_run0 0 0 0 8 (133296330938355) false).map Grid.toRows)
private def box21991_12_gram13_left : Option (Grid 12) := box21991_12_gram13_leftRows.map Grid.ofRows
private theorem box21991_12_gram13_left_eq : splitChild? row21991Orientation.signs box21991_12_gram13_run0 0 0 0 8 (133296330938355) false = box21991_12_gram13_left := by decide +kernel

private def box21991_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram13_run0 0 0 0 8 (133296330938355) true).map Grid.toRows)
private def box21991_12_gram13_right : Option (Grid 12) := box21991_12_gram13_rightRows.map Grid.ofRows
private theorem box21991_12_gram13_right_eq : splitChild? row21991Orientation.signs box21991_12_gram13_run0 0 0 0 8 (133296330938355) true = box21991_12_gram13_right := by decide +kernel

private def box21991_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram13_left.bind (run row21991Orientation.signs 8 0xa284a264428182418421218081308210))).map Grid.toRows)
private def box21991_12_gram14_run0 : Option (Grid 12) := box21991_12_gram14_run0Rows.map Grid.ofRows
private theorem box21991_12_gram14_run0_eq : (box21991_12_gram13_left.bind (run row21991Orientation.signs 8 0xa284a264428182418421218081308210)) = box21991_12_gram14_run0 := by decide +kernel

private theorem box21991_12_gram14_run : box21991_12_gram13_left.bind (run row21991Orientation.signs 8 0xa284a264428182418421218081308210) = box21991_12_gram14_run0 :=
  box21991_12_gram14_run0_eq

def box21991_12_gram14 : Tree 12 := .close 8 0xa284a264428182418421218081308210
private theorem box21991_12_gram14_checked : box21991_12_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram14_run (by decide +kernel)

private def box21991_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram13_right.bind (run row21991Orientation.signs 32 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273215365826182a53297b086a094a063a0b690a6908690a960a6408640a1307130851053103210a3b873b8b387b087a087b3759083508140817380218082708130))).map Grid.toRows)
private def box21991_12_gram15_run0 : Option (Grid 12) := box21991_12_gram15_run0Rows.map Grid.ofRows
private theorem box21991_12_gram15_run0_eq : (box21991_12_gram13_right.bind (run row21991Orientation.signs 32 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273215365826182a53297b086a094a063a0b690a6908690a960a6408640a1307130851053103210a3b873b8b387b087a087b3759083508140817380218082708130)) = box21991_12_gram15_run0 := by decide +kernel

private def box21991_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram15_run0.bind (run row21991Orientation.signs 32 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273))).map Grid.toRows)
private def box21991_12_gram15_run32 : Option (Grid 12) := box21991_12_gram15_run32Rows.map Grid.ofRows
private theorem box21991_12_gram15_run32_eq : (box21991_12_gram15_run0.bind (run row21991Orientation.signs 32 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273)) = box21991_12_gram15_run32 := by decide +kernel

private def box21991_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram15_run32.bind (run row21991Orientation.signs 1 0x6198))).map Grid.toRows)
private def box21991_12_gram15_run64 : Option (Grid 12) := box21991_12_gram15_run64Rows.map Grid.ofRows
private theorem box21991_12_gram15_run64_eq : (box21991_12_gram15_run32.bind (run row21991Orientation.signs 1 0x6198)) = box21991_12_gram15_run64 := by decide +kernel

private theorem box21991_12_gram15_run : box21991_12_gram13_right.bind (run row21991Orientation.signs 65 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273215365826182a53297b086a094a063a0b690a6908690a960a6408640a1307130851053103210a3b873b8b387b087a087b3759083508140817380218082708130) = box21991_12_gram15_run64 :=
  run_from_eq row21991Orientation.signs 32 33 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273215365826182a53297b086a094a063a0b690a6908690a960a6408640a1307130851053103210a3b873b8b387b087a087b3759083508140817380218082708130 box21991_12_gram15_run0_eq (run_from_eq row21991Orientation.signs 32 1 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273 box21991_12_gram15_run32_eq (box21991_12_gram15_run64_eq))

def box21991_12_gram15 : Tree 12 := .close 65 0x619898b791b797b5b17586939863916361829562635286b16581862192a032a08690a240824085ba63a9a5b875b8a3b871b8b3874296b375b17561a460a492a3a273215365826182a53297b086a094a063a0b690a6908690a960a6408640a1307130851053103210a3b873b8b387b087a087b3759083508140817380218082708130
private theorem box21991_12_gram15_checked : box21991_12_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram15_run (by decide +kernel)

def box21991_12_gram13 : Tree 12 := .split 29 0x73b84296b37592a3a253a3b873b8b387b37594a0a69073b898b7a097b375908397b073b898b7b097b37597b073b8b087a087b375428173808270 0 8 (133296330938355) box21991_12_gram14 box21991_12_gram15
private theorem box21991_12_gram13_checked : box21991_12_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram13_run box21991_12_gram13_left_eq box21991_12_gram13_right_eq box21991_12_gram14_checked box21991_12_gram15_checked

def box21991_12_gram11 : Tree 12 := .split 33 0x90839840946092a39083a25398403210215394a094603210908321539840321090832153946098403210908321535310321097b8a087b08350814081218098408130 0 7 (190576633059868) box21991_12_gram12 box21991_12_gram13
private theorem box21991_12_gram11_checked : box21991_12_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram11_run box21991_12_gram11_left_eq box21991_12_gram11_right_eq box21991_12_gram12_checked box21991_12_gram13_checked

def box21991_12_gram9 : Tree 12 := .split 0 0x0 0 8 (118163599958912) box21991_12_gram10 box21991_12_gram11
private theorem box21991_12_gram9_checked : box21991_12_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram9_run box21991_12_gram9_left_eq box21991_12_gram9_right_eq box21991_12_gram10_checked box21991_12_gram11_checked

def box21991_12_gram5 : Tree 12 := .split 5 0x21533210215332102180 0 7 (172193280284163) box21991_12_gram6 box21991_12_gram9
theorem box21991_12_gram5_checked : box21991_12_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram5_run box21991_12_gram5_left_eq box21991_12_gram5_right_eq box21991_12_gram6_checked box21991_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

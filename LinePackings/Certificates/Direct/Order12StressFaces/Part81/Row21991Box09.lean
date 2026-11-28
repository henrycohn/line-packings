module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box21991_9_start : Option (Grid 12) := box21991_9_startRows.map Grid.ofRows
private theorem box21991_9_start_eq : (some (angleStart row21991Pattern row21991Cuts (207482242207841, 207851678114774))) = box21991_9_start := by decide +kernel

private def box21991_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_start.bind (run row21991Orientation.signs 18 0x21538051502121303210738597a321532130321097ba85b7a2b773852153946021303210))).map Grid.toRows)
private def box21991_9_gram0_run0 : Option (Grid 12) := box21991_9_gram0_run0Rows.map Grid.ofRows
private theorem box21991_9_gram0_run0_eq : (box21991_9_start.bind (run row21991Orientation.signs 18 0x21538051502121303210738597a321532130321097ba85b7a2b773852153946021303210)) = box21991_9_gram0_run0 := by decide +kernel

private theorem box21991_9_gram0_run : box21991_9_start.bind (run row21991Orientation.signs 18 0x21538051502121303210738597a321532130321097ba85b7a2b773852153946021303210) = box21991_9_gram0_run0 :=
  box21991_9_gram0_run0_eq

private def box21991_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram0_run0 0 0 0 7 (132896516141806) false).map Grid.toRows)
private def box21991_9_gram0_left : Option (Grid 12) := box21991_9_gram0_leftRows.map Grid.ofRows
private theorem box21991_9_gram0_left_eq : splitChild? row21991Orientation.signs box21991_9_gram0_run0 0 0 0 7 (132896516141806) false = box21991_9_gram0_left := by decide +kernel

private def box21991_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram0_run0 0 0 0 7 (132896516141806) true).map Grid.toRows)
private def box21991_9_gram0_right : Option (Grid 12) := box21991_9_gram0_rightRows.map Grid.ofRows
private theorem box21991_9_gram0_right_eq : splitChild? row21991Orientation.signs box21991_9_gram0_run0 0 0 0 7 (132896516141806) true = box21991_9_gram0_right := by decide +kernel

private def box21991_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram0_left.bind (run row21991Orientation.signs 26 0xa0728271a273502171307320321082a7a27321537032213073203210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21991_9_gram1_run0 : Option (Grid 12) := box21991_9_gram1_run0Rows.map Grid.ofRows
private theorem box21991_9_gram1_run0_eq : (box21991_9_gram0_left.bind (run row21991Orientation.signs 26 0xa0728271a273502171307320321082a7a27321537032213073203210215321303210215321303210215321303210215321303210)) = box21991_9_gram1_run0 := by decide +kernel

private theorem box21991_9_gram1_run : box21991_9_gram0_left.bind (run row21991Orientation.signs 26 0xa0728271a273502171307320321082a7a27321537032213073203210215321303210215321303210215321303210215321303210) = box21991_9_gram1_run0 :=
  box21991_9_gram1_run0_eq

private def box21991_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram1_run0 0 0 0 8 (150349878778687) false).map Grid.toRows)
private def box21991_9_gram1_left : Option (Grid 12) := box21991_9_gram1_leftRows.map Grid.ofRows
private theorem box21991_9_gram1_left_eq : splitChild? row21991Orientation.signs box21991_9_gram1_run0 0 0 0 8 (150349878778687) false = box21991_9_gram1_left := by decide +kernel

private def box21991_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram1_run0 0 0 0 8 (150349878778687) true).map Grid.toRows)
private def box21991_9_gram1_right : Option (Grid 12) := box21991_9_gram1_rightRows.map Grid.ofRows
private theorem box21991_9_gram1_right_eq : splitChild? row21991Orientation.signs box21991_9_gram1_run0 0 0 0 8 (150349878778687) true = box21991_9_gram1_right := by decide +kernel

private def box21991_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram1_left.bind (run row21991Orientation.signs 32 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b02180813071307320531082103210b4a7b487b087b075a27321537032508182718051a6907490218094608130713073205310321097b8b087a087908350818051218098408130))).map Grid.toRows)
private def box21991_9_gram2_run0 : Option (Grid 12) := box21991_9_gram2_run0Rows.map Grid.ofRows
private theorem box21991_9_gram2_run0_eq : (box21991_9_gram1_left.bind (run row21991Orientation.signs 32 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b02180813071307320531082103210b4a7b487b087b075a27321537032508182718051a6907490218094608130713073205310321097b8b087a087908350818051218098408130)) = box21991_9_gram2_run0 := by decide +kernel

private def box21991_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram2_run0.bind (run row21991Orientation.signs 32 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b0218081307130))).map Grid.toRows)
private def box21991_9_gram2_run32 : Option (Grid 12) := box21991_9_gram2_run32Rows.map Grid.ofRows
private theorem box21991_9_gram2_run32_eq : (box21991_9_gram2_run0.bind (run row21991Orientation.signs 32 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b0218081307130)) = box21991_9_gram2_run32 := by decide +kernel

private def box21991_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram2_run32.bind (run row21991Orientation.signs 11 0xa96363a2a362a632a640321063a940b7b4a7a287a087))).map Grid.toRows)
private def box21991_9_gram2_run64 : Option (Grid 12) := box21991_9_gram2_run64Rows.map Grid.ofRows
private theorem box21991_9_gram2_run64_eq : (box21991_9_gram2_run32.bind (run row21991Orientation.signs 11 0xa96363a2a362a632a640321063a940b7b4a7a287a087)) = box21991_9_gram2_run64 := by decide +kernel

private theorem box21991_9_gram2_run : box21991_9_gram1_left.bind (run row21991Orientation.signs 75 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b02180813071307320531082103210b4a7b487b087b075a27321537032508182718051a6907490218094608130713073205310321097b8b087a087908350818051218098408130) = box21991_9_gram2_run64 :=
  run_from_eq row21991Orientation.signs 32 43 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b02180813071307320531082103210b4a7b487b087b075a27321537032508182718051a6907490218094608130713073205310321097b8b087a087908350818051218098408130 box21991_9_gram2_run0_eq (run_from_eq row21991Orientation.signs 32 11 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b0218081307130 box21991_9_gram2_run32_eq (box21991_9_gram2_run64_eq))

def box21991_9_gram2 : Tree 12 := .close 75 0xa96363a2a362a632a640321063a940b7b4a7a287a087b07570b42153a0328271805174b063a02180a64081307130732053108210321040b7b4a7a287a087b07570b4b0842153a03250818271805174b02180813071307320531082103210b4a7b487b087b075a27321537032508182718051a6907490218094608130713073205310321097b8b087a087908350818051218098408130
private theorem box21991_9_gram2_checked : box21991_9_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram2_run (by decide +kernel)

private def box21991_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram1_right.bind (run row21991Orientation.signs 32 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b0874296b08492a37083a0728072b4a782a7a28794a0b49074908270b64082a7a287b087b0837083a072807297b094a0b370827082a7a287b087b075a08470838270))).map Grid.toRows)
private def box21991_9_gram3_run0 : Option (Grid 12) := box21991_9_gram3_run0Rows.map Grid.ofRows
private theorem box21991_9_gram3_run0_eq : (box21991_9_gram1_right.bind (run row21991Orientation.signs 32 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b0874296b08492a37083a0728072b4a782a7a28794a0b49074908270b64082a7a287b087b0837083a072807297b094a0b370827082a7a287b087b075a08470838270)) = box21991_9_gram3_run0 := by decide +kernel

private def box21991_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram3_run0.bind (run row21991Orientation.signs 17 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b087))).map Grid.toRows)
private def box21991_9_gram3_run32 : Option (Grid 12) := box21991_9_gram3_run32Rows.map Grid.ofRows
private theorem box21991_9_gram3_run32_eq : (box21991_9_gram3_run0.bind (run row21991Orientation.signs 17 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b087)) = box21991_9_gram3_run32 := by decide +kernel

private theorem box21991_9_gram3_run : box21991_9_gram1_right.bind (run row21991Orientation.signs 49 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b0874296b08492a37083a0728072b4a782a7a28794a0b49074908270b64082a7a287b087b0837083a072807297b094a0b370827082a7a287b087b075a08470838270) = box21991_9_gram3_run32 :=
  run_from_eq row21991Orientation.signs 32 17 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b0874296b08492a37083a0728072b4a782a7a28794a0b49074908270b64082a7a287b087b0837083a072807297b094a0b370827082a7a287b087b075a08470838270 box21991_9_gram3_run0_eq (box21991_9_gram3_run32_eq)

def box21991_9_gram3 : Tree 12 := .close 49 0xa043431040b7b4a7b097b08770b443a2976276b074b0b4a092a042a0b690a287b0874296b08492a37083a0728072b4a782a7a28794a0b49074908270b64082a7a287b087b0837083a072807297b094a0b370827082a7a287b087b075a08470838270
private theorem box21991_9_gram3_checked : box21991_9_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box21991_9_gram3_run (by decide +kernel)

def box21991_9_gram1 : Tree 12 := .split 26 0xa0728271a273502171307320321082a7a27321537032213073203210215321303210215321303210215321303210215321303210 0 8 (150349878778687) box21991_9_gram2 box21991_9_gram3
private theorem box21991_9_gram1_checked : box21991_9_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21991_9_gram1_run box21991_9_gram1_left_eq box21991_9_gram1_right_eq box21991_9_gram2_checked box21991_9_gram3_checked

private def box21991_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram0_right.bind (run row21991Orientation.signs 3 0x321082a7a273))).map Grid.toRows)
private def box21991_9_gram4_run0 : Option (Grid 12) := box21991_9_gram4_run0Rows.map Grid.ofRows
private theorem box21991_9_gram4_run0_eq : (box21991_9_gram0_right.bind (run row21991Orientation.signs 3 0x321082a7a273)) = box21991_9_gram4_run0 := by decide +kernel

private theorem box21991_9_gram4_run : box21991_9_gram0_right.bind (run row21991Orientation.signs 3 0x321082a7a273) = box21991_9_gram4_run0 :=
  box21991_9_gram4_run0_eq

private def box21991_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram4_run0 0 0 0 8 (150349878778687) false).map Grid.toRows)
private def box21991_9_gram4_left : Option (Grid 12) := box21991_9_gram4_leftRows.map Grid.ofRows
private theorem box21991_9_gram4_left_eq : splitChild? row21991Orientation.signs box21991_9_gram4_run0 0 0 0 8 (150349878778687) false = box21991_9_gram4_left := by decide +kernel

private def box21991_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram4_run0 0 0 0 8 (150349878778687) true).map Grid.toRows)
private def box21991_9_gram4_right : Option (Grid 12) := box21991_9_gram4_rightRows.map Grid.ofRows
private theorem box21991_9_gram4_right_eq : splitChild? row21991Orientation.signs box21991_9_gram4_run0 0 0 0 8 (150349878778687) true = box21991_9_gram4_right := by decide +kernel

private def box21991_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram4_left.bind (run row21991Orientation.signs 32 0x5081805194a08690946098408130a087908380519460984081309083215380519460984081305310321090838051946098408130908350818051218094609840813090838051984081308051813080518130))).map Grid.toRows)
private def box21991_9_gram5_run0 : Option (Grid 12) := box21991_9_gram5_run0Rows.map Grid.ofRows
private theorem box21991_9_gram5_run0_eq : (box21991_9_gram4_left.bind (run row21991Orientation.signs 32 0x5081805194a08690946098408130a087908380519460984081309083215380519460984081305310321090838051946098408130908350818051218094609840813090838051984081308051813080518130)) = box21991_9_gram5_run0 := by decide +kernel

private def box21991_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram5_run0.bind (run row21991Orientation.signs 9 0x5081805194a08690946098408130a0879083))).map Grid.toRows)
private def box21991_9_gram5_run32 : Option (Grid 12) := box21991_9_gram5_run32Rows.map Grid.ofRows
private theorem box21991_9_gram5_run32_eq : (box21991_9_gram5_run0.bind (run row21991Orientation.signs 9 0x5081805194a08690946098408130a0879083)) = box21991_9_gram5_run32 := by decide +kernel

private theorem box21991_9_gram5_run : box21991_9_gram4_left.bind (run row21991Orientation.signs 41 0x5081805194a08690946098408130a087908380519460984081309083215380519460984081305310321090838051946098408130908350818051218094609840813090838051984081308051813080518130) = box21991_9_gram5_run32 :=
  run_from_eq row21991Orientation.signs 32 9 0x5081805194a08690946098408130a087908380519460984081309083215380519460984081305310321090838051946098408130908350818051218094609840813090838051984081308051813080518130 box21991_9_gram5_run0_eq (box21991_9_gram5_run32_eq)

private def box21991_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram5_run32 0 0 0 7 (170374097128290) false).map Grid.toRows)
private def box21991_9_gram5_left : Option (Grid 12) := box21991_9_gram5_leftRows.map Grid.ofRows
private theorem box21991_9_gram5_left_eq : splitChild? row21991Orientation.signs box21991_9_gram5_run32 0 0 0 7 (170374097128290) false = box21991_9_gram5_left := by decide +kernel

private def box21991_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram5_run32 0 0 0 7 (170374097128290) true).map Grid.toRows)
private def box21991_9_gram5_right : Option (Grid 12) := box21991_9_gram5_rightRows.map Grid.ofRows
private theorem box21991_9_gram5_right_eq : splitChild? row21991Orientation.signs box21991_9_gram5_run32 0 0 0 7 (170374097128290) true = box21991_9_gram5_right := by decide +kernel

private def box21991_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram5_left.bind (run row21991Orientation.signs 32 0x631063a960a96184a064908386536072a6326532805165317690a9409840813061305310321063a997b876a49083215363a25081805194a063a0a690749021809460a9409840a640864081305310321097b8a087908321535081805121809840813053103210))).map Grid.toRows)
private def box21991_9_gram6_run0 : Option (Grid 12) := box21991_9_gram6_run0Rows.map Grid.ofRows
private theorem box21991_9_gram6_run0_eq : (box21991_9_gram5_left.bind (run row21991Orientation.signs 32 0x631063a960a96184a064908386536072a6326532805165317690a9409840813061305310321063a997b876a49083215363a25081805194a063a0a690749021809460a9409840a640864081305310321097b8a087908321535081805121809840813053103210)) = box21991_9_gram6_run0 := by decide +kernel

private def box21991_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram6_run0.bind (run row21991Orientation.signs 19 0x631063a960a96184a064908386536072a6326532805165317690a94098408130613053103210))).map Grid.toRows)
private def box21991_9_gram6_run32 : Option (Grid 12) := box21991_9_gram6_run32Rows.map Grid.ofRows
private theorem box21991_9_gram6_run32_eq : (box21991_9_gram6_run0.bind (run row21991Orientation.signs 19 0x631063a960a96184a064908386536072a6326532805165317690a94098408130613053103210)) = box21991_9_gram6_run32 := by decide +kernel

private theorem box21991_9_gram6_run : box21991_9_gram5_left.bind (run row21991Orientation.signs 51 0x631063a960a96184a064908386536072a6326532805165317690a9409840813061305310321063a997b876a49083215363a25081805194a063a0a690749021809460a9409840a640864081305310321097b8a087908321535081805121809840813053103210) = box21991_9_gram6_run32 :=
  run_from_eq row21991Orientation.signs 32 19 0x631063a960a96184a064908386536072a6326532805165317690a9409840813061305310321063a997b876a49083215363a25081805194a063a0a690749021809460a9409840a640864081305310321097b8a087908321535081805121809840813053103210 box21991_9_gram6_run0_eq (box21991_9_gram6_run32_eq)

def box21991_9_gram6 : Tree 12 := .close 51 0x631063a960a96184a064908386536072a6326532805165317690a9409840813061305310321063a997b876a49083215363a25081805194a063a0a690749021809460a9409840a640864081305310321097b8a087908321535081805121809840813053103210
private theorem box21991_9_gram6_checked : box21991_9_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram6_run (by decide +kernel)

private theorem box21991_9_gram7_run : box21991_9_gram5_right.bind (run row21991Orientation.signs 0 0x0) = box21991_9_gram5_right :=
  run_from_zero row21991Orientation.signs 0 box21991_9_gram5_right

private def box21991_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram5_right 0 0 0 8 (127167401982462) false).map Grid.toRows)
private def box21991_9_gram7_left : Option (Grid 12) := box21991_9_gram7_leftRows.map Grid.ofRows
private theorem box21991_9_gram7_left_eq : splitChild? row21991Orientation.signs box21991_9_gram5_right 0 0 0 8 (127167401982462) false = box21991_9_gram7_left := by decide +kernel

private def box21991_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram5_right 0 0 0 8 (127167401982462) true).map Grid.toRows)
private def box21991_9_gram7_right : Option (Grid 12) := box21991_9_gram7_rightRows.map Grid.ofRows
private theorem box21991_9_gram7_right_eq : splitChild? row21991Orientation.signs box21991_9_gram5_right 0 0 0 8 (127167401982462) true = box21991_9_gram7_right := by decide +kernel

private def box21991_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram7_left.bind (run row21991Orientation.signs 4 0x1085508181308510))).map Grid.toRows)
private def box21991_9_gram8_run0 : Option (Grid 12) := box21991_9_gram8_run0Rows.map Grid.ofRows
private theorem box21991_9_gram8_run0_eq : (box21991_9_gram7_left.bind (run row21991Orientation.signs 4 0x1085508181308510)) = box21991_9_gram8_run0 := by decide +kernel

private theorem box21991_9_gram8_run : box21991_9_gram7_left.bind (run row21991Orientation.signs 4 0x1085508181308510) = box21991_9_gram8_run0 :=
  box21991_9_gram8_run0_eq

def box21991_9_gram8 : Tree 12 := .close 4 0x1085508181308510
private theorem box21991_9_gram8_checked : box21991_9_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram8_run (by decide +kernel)

private def box21991_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram7_right.bind (run row21991Orientation.signs 31 0x9064908360424231403194a0a9409840431040a94296a09492a3a273435194a094603210a3b873b8b387a087b37590835481438140817380218098408130))).map Grid.toRows)
private def box21991_9_gram9_run0 : Option (Grid 12) := box21991_9_gram9_run0Rows.map Grid.ofRows
private theorem box21991_9_gram9_run0_eq : (box21991_9_gram7_right.bind (run row21991Orientation.signs 31 0x9064908360424231403194a0a9409840431040a94296a09492a3a273435194a094603210a3b873b8b387a087b37590835481438140817380218098408130)) = box21991_9_gram9_run0 := by decide +kernel

private theorem box21991_9_gram9_run : box21991_9_gram7_right.bind (run row21991Orientation.signs 31 0x9064908360424231403194a0a9409840431040a94296a09492a3a273435194a094603210a3b873b8b387a087b37590835481438140817380218098408130) = box21991_9_gram9_run0 :=
  box21991_9_gram9_run0_eq

def box21991_9_gram9 : Tree 12 := .close 31 0x9064908360424231403194a0a9409840431040a94296a09492a3a273435194a094603210a3b873b8b387a087b37590835481438140817380218098408130
private theorem box21991_9_gram9_checked : box21991_9_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box21991_9_gram9_run (by decide +kernel)

def box21991_9_gram7 : Tree 12 := .split 0 0x0 0 8 (127167401982462) box21991_9_gram8 box21991_9_gram9
private theorem box21991_9_gram7_checked : box21991_9_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram7_run box21991_9_gram7_left_eq box21991_9_gram7_right_eq box21991_9_gram8_checked box21991_9_gram9_checked

def box21991_9_gram5 : Tree 12 := .split 41 0x5081805194a08690946098408130a087908380519460984081309083215380519460984081305310321090838051946098408130908350818051218094609840813090838051984081308051813080518130 0 7 (170374097128290) box21991_9_gram6 box21991_9_gram7
private theorem box21991_9_gram5_checked : box21991_9_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_9_gram5_run box21991_9_gram5_left_eq box21991_9_gram5_right_eq box21991_9_gram6_checked box21991_9_gram7_checked

private theorem box21991_9_gram10_run : box21991_9_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_9_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_9_gram4_right

private def box21991_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram4_right 0 0 0 7 (170374097128290) false).map Grid.toRows)
private def box21991_9_gram10_left : Option (Grid 12) := box21991_9_gram10_leftRows.map Grid.ofRows
private theorem box21991_9_gram10_left_eq : splitChild? row21991Orientation.signs box21991_9_gram4_right 0 0 0 7 (170374097128290) false = box21991_9_gram10_left := by decide +kernel

private def box21991_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram4_right 0 0 0 7 (170374097128290) true).map Grid.toRows)
private def box21991_9_gram10_right : Option (Grid 12) := box21991_9_gram10_rightRows.map Grid.ofRows
private theorem box21991_9_gram10_right_eq : splitChild? row21991Orientation.signs box21991_9_gram4_right 0 0 0 7 (170374097128290) true = box21991_9_gram10_right := by decide +kernel

private def box21991_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram10_left.bind (run row21991Orientation.signs 24 0xb0a6a096b07690a376b0b6a0b690a640b0a7a094607276b094a0b6909460607276b0b690b6a990a3a690b087a087b075))).map Grid.toRows)
private def box21991_9_gram11_run0 : Option (Grid 12) := box21991_9_gram11_run0Rows.map Grid.ofRows
private theorem box21991_9_gram11_run0_eq : (box21991_9_gram10_left.bind (run row21991Orientation.signs 24 0xb0a6a096b07690a376b0b6a0b690a640b0a7a094607276b094a0b6909460607276b0b690b6a990a3a690b087a087b075)) = box21991_9_gram11_run0 := by decide +kernel

private theorem box21991_9_gram11_run : box21991_9_gram10_left.bind (run row21991Orientation.signs 24 0xb0a6a096b07690a376b0b6a0b690a640b0a7a094607276b094a0b6909460607276b0b690b6a990a3a690b087a087b075) = box21991_9_gram11_run0 :=
  box21991_9_gram11_run0_eq

def box21991_9_gram11 : Tree 12 := .close 24 0xb0a6a096b07690a376b0b6a0b690a640b0a7a094607276b094a0b6909460607276b0b690b6a990a3a690b087a087b075
private theorem box21991_9_gram11_checked : box21991_9_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram11_run (by decide +kernel)

private def box21991_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram10_right.bind (run row21991Orientation.signs 2 0xb6a9b375))).map Grid.toRows)
private def box21991_9_gram12_run0 : Option (Grid 12) := box21991_9_gram12_run0Rows.map Grid.ofRows
private theorem box21991_9_gram12_run0_eq : (box21991_9_gram10_right.bind (run row21991Orientation.signs 2 0xb6a9b375)) = box21991_9_gram12_run0 := by decide +kernel

private theorem box21991_9_gram12_run : box21991_9_gram10_right.bind (run row21991Orientation.signs 2 0xb6a9b375) = box21991_9_gram12_run0 :=
  box21991_9_gram12_run0_eq

private def box21991_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram12_run0 0 0 0 8 (179100778446730) false).map Grid.toRows)
private def box21991_9_gram12_left : Option (Grid 12) := box21991_9_gram12_leftRows.map Grid.ofRows
private theorem box21991_9_gram12_left_eq : splitChild? row21991Orientation.signs box21991_9_gram12_run0 0 0 0 8 (179100778446730) false = box21991_9_gram12_left := by decide +kernel

private def box21991_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram12_run0 0 0 0 8 (179100778446730) true).map Grid.toRows)
private def box21991_9_gram12_right : Option (Grid 12) := box21991_9_gram12_rightRows.map Grid.ofRows
private theorem box21991_9_gram12_right_eq : splitChild? row21991Orientation.signs box21991_9_gram12_run0 0 0 0 8 (179100778446730) true = box21991_9_gram12_right := by decide +kernel

private def box21991_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram12_left.bind (run row21991Orientation.signs 9 0x9083b6909840b087b0839083438198408130))).map Grid.toRows)
private def box21991_9_gram13_run0 : Option (Grid 12) := box21991_9_gram13_run0Rows.map Grid.ofRows
private theorem box21991_9_gram13_run0_eq : (box21991_9_gram12_left.bind (run row21991Orientation.signs 9 0x9083b6909840b087b0839083438198408130)) = box21991_9_gram13_run0 := by decide +kernel

private theorem box21991_9_gram13_run : box21991_9_gram12_left.bind (run row21991Orientation.signs 9 0x9083b6909840b087b0839083438198408130) = box21991_9_gram13_run0 :=
  box21991_9_gram13_run0_eq

private def box21991_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram13_run0 0 0 0 7 (189112887621532) false).map Grid.toRows)
private def box21991_9_gram13_left : Option (Grid 12) := box21991_9_gram13_leftRows.map Grid.ofRows
private theorem box21991_9_gram13_left_eq : splitChild? row21991Orientation.signs box21991_9_gram13_run0 0 0 0 7 (189112887621532) false = box21991_9_gram13_left := by decide +kernel

private def box21991_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram13_run0 0 0 0 7 (189112887621532) true).map Grid.toRows)
private def box21991_9_gram13_right : Option (Grid 12) := box21991_9_gram13_rightRows.map Grid.ofRows
private theorem box21991_9_gram13_right_eq : splitChild? row21991Orientation.signs box21991_9_gram13_run0 0 0 0 7 (189112887621532) true = box21991_9_gram13_right := by decide +kernel

private def box21991_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram13_left.bind (run row21991Orientation.signs 15 0x3160613063a961a4607276b063a0a690a960a640a130b087a087607276b0))).map Grid.toRows)
private def box21991_9_gram14_run0 : Option (Grid 12) := box21991_9_gram14_run0Rows.map Grid.ofRows
private theorem box21991_9_gram14_run0_eq : (box21991_9_gram13_left.bind (run row21991Orientation.signs 15 0x3160613063a961a4607276b063a0a690a960a640a130b087a087607276b0)) = box21991_9_gram14_run0 := by decide +kernel

private theorem box21991_9_gram14_run : box21991_9_gram13_left.bind (run row21991Orientation.signs 15 0x3160613063a961a4607276b063a0a690a960a640a130b087a087607276b0) = box21991_9_gram14_run0 :=
  box21991_9_gram14_run0_eq

def box21991_9_gram14 : Tree 12 := .close 15 0x3160613063a961a4607276b063a0a690a960a640a130b087a087607276b0
private theorem box21991_9_gram14_checked : box21991_9_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram14_run (by decide +kernel)

private def box21991_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram13_right.bind (run row21991Orientation.signs 32 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4a273428194a092a032a0a1302130a3b873b8b3874296b37590a3a27394a092a032a0a3b873b8b387b37590a3a27332a0a3b873b8b387a087b375a27382707320))).map Grid.toRows)
private def box21991_9_gram15_run0 : Option (Grid 12) := box21991_9_gram15_run0Rows.map Grid.ofRows
private theorem box21991_9_gram15_run0_eq : (box21991_9_gram13_right.bind (run row21991Orientation.signs 32 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4a273428194a092a032a0a1302130a3b873b8b3874296b37590a3a27394a092a032a0a3b873b8b387b37590a3a27332a0a3b873b8b387a087b375a27382707320)) = box21991_9_gram15_run0 := by decide +kernel

private def box21991_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram15_run0.bind (run row21991Orientation.signs 32 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4))).map Grid.toRows)
private def box21991_9_gram15_run32 : Option (Grid 12) := box21991_9_gram15_run32Rows.map Grid.ofRows
private theorem box21991_9_gram15_run32_eq : (box21991_9_gram15_run0.bind (run row21991Orientation.signs 32 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4)) = box21991_9_gram15_run32 := by decide +kernel

private def box21991_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram15_run32.bind (run row21991Orientation.signs 1 0xa960))).map Grid.toRows)
private def box21991_9_gram15_run64 : Option (Grid 12) := box21991_9_gram15_run64Rows.map Grid.ofRows
private theorem box21991_9_gram15_run64_eq : (box21991_9_gram15_run32.bind (run row21991Orientation.signs 1 0xa960)) = box21991_9_gram15_run64 := by decide +kernel

private theorem box21991_9_gram15_run : box21991_9_gram13_right.bind (run row21991Orientation.signs 65 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4a273428194a092a032a0a1302130a3b873b8b3874296b37590a3a27394a092a032a0a3b873b8b387b37590a3a27332a0a3b873b8b387a087b375a27382707320) = box21991_9_gram15_run64 :=
  run_from_eq row21991Orientation.signs 32 33 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4a273428194a092a032a0a1302130a3b873b8b3874296b37590a3a27394a092a032a0a3b873b8b387b37590a3a27332a0a3b873b8b387a087b375a27382707320 box21991_9_gram15_run0_eq (run_from_eq row21991Orientation.signs 32 1 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4 box21991_9_gram15_run32_eq (box21991_9_gram15_run64_eq))

def box21991_9_gram15 : Tree 12 := .close 65 0xa960a640a62060a4a06440314321a69021303210429621a492a390a3a27343a2428121303210a3b8b387429621a492a3a273428121303210a3b873b84296b37521a4a273428194a092a032a0a1302130a3b873b8b3874296b37590a3a27394a092a032a0a3b873b8b387b37590a3a27332a0a3b873b8b387a087b375a27382707320
private theorem box21991_9_gram15_checked : box21991_9_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box21991_9_gram15_run (by decide +kernel)

def box21991_9_gram13 : Tree 12 := .split 9 0x9083b6909840b087b0839083438198408130 0 7 (189112887621532) box21991_9_gram14 box21991_9_gram15
private theorem box21991_9_gram13_checked : box21991_9_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box21991_9_gram13_run box21991_9_gram13_left_eq box21991_9_gram13_right_eq box21991_9_gram14_checked box21991_9_gram15_checked

private def box21991_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram12_right.bind (run row21991Orientation.signs 9 0xb690a28790a382a7a287b087a087b0838230))).map Grid.toRows)
private def box21991_9_gram16_run0 : Option (Grid 12) := box21991_9_gram16_run0Rows.map Grid.ofRows
private theorem box21991_9_gram16_run0_eq : (box21991_9_gram12_right.bind (run row21991Orientation.signs 9 0xb690a28790a382a7a287b087a087b0838230)) = box21991_9_gram16_run0 := by decide +kernel

private theorem box21991_9_gram16_run : box21991_9_gram12_right.bind (run row21991Orientation.signs 9 0xb690a28790a382a7a287b087a087b0838230) = box21991_9_gram16_run0 :=
  box21991_9_gram16_run0_eq

private def box21991_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram16_run0 0 0 0 7 (189112887621532) false).map Grid.toRows)
private def box21991_9_gram16_left : Option (Grid 12) := box21991_9_gram16_leftRows.map Grid.ofRows
private theorem box21991_9_gram16_left_eq : splitChild? row21991Orientation.signs box21991_9_gram16_run0 0 0 0 7 (189112887621532) false = box21991_9_gram16_left := by decide +kernel

private def box21991_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram16_run0 0 0 0 7 (189112887621532) true).map Grid.toRows)
private def box21991_9_gram16_right : Option (Grid 12) := box21991_9_gram16_rightRows.map Grid.ofRows
private theorem box21991_9_gram16_right_eq : splitChild? row21991Orientation.signs box21991_9_gram16_run0 0 0 0 7 (189112887621532) true = box21991_9_gram16_right := by decide +kernel

private def box21991_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram16_left.bind (run row21991Orientation.signs 32 0x21702140421040b721874296b475719491849164548174b094a0a940984084ba74ba40a998b761a4a094976297b094a0a690b490a9609460213092a390a3b4a094a032a0b490a640a1307130b087a087607276b07380))).map Grid.toRows)
private def box21991_9_gram17_run0 : Option (Grid 12) := box21991_9_gram17_run0Rows.map Grid.ofRows
private theorem box21991_9_gram17_run0_eq : (box21991_9_gram16_left.bind (run row21991Orientation.signs 32 0x21702140421040b721874296b475719491849164548174b094a0a940984084ba74ba40a998b761a4a094976297b094a0a690b490a9609460213092a390a3b4a094a032a0b490a640a1307130b087a087607276b07380)) = box21991_9_gram17_run0 := by decide +kernel

private def box21991_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram17_run0.bind (run row21991Orientation.signs 11 0x21702140421040b721874296b4757194918491645481))).map Grid.toRows)
private def box21991_9_gram17_run32 : Option (Grid 12) := box21991_9_gram17_run32Rows.map Grid.ofRows
private theorem box21991_9_gram17_run32_eq : (box21991_9_gram17_run0.bind (run row21991Orientation.signs 11 0x21702140421040b721874296b4757194918491645481)) = box21991_9_gram17_run32 := by decide +kernel

private theorem box21991_9_gram17_run : box21991_9_gram16_left.bind (run row21991Orientation.signs 43 0x21702140421040b721874296b475719491849164548174b094a0a940984084ba74ba40a998b761a4a094976297b094a0a690b490a9609460213092a390a3b4a094a032a0b490a640a1307130b087a087607276b07380) = box21991_9_gram17_run32 :=
  run_from_eq row21991Orientation.signs 32 11 0x21702140421040b721874296b475719491849164548174b094a0a940984084ba74ba40a998b761a4a094976297b094a0a690b490a9609460213092a390a3b4a094a032a0b490a640a1307130b087a087607276b07380 box21991_9_gram17_run0_eq (box21991_9_gram17_run32_eq)

def box21991_9_gram17 : Tree 12 := .close 43 0x21702140421040b721874296b475719491849164548174b094a0a940984084ba74ba40a998b761a4a094976297b094a0a690b490a9609460213092a390a3b4a094a032a0b490a640a1307130b087a087607276b07380
private theorem box21991_9_gram17_checked : box21991_9_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram17_run (by decide +kernel)

private def box21991_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram16_right.bind (run row21991Orientation.signs 32 0x403190a343a24231429692a343a294a032a04031a3b8b3874296b37543a2428194a032a02130a3b873b8b3874296b37592a390a394a032a0a3b873b8b387a087b37573807320))).map Grid.toRows)
private def box21991_9_gram18_run0 : Option (Grid 12) := box21991_9_gram18_run0Rows.map Grid.ofRows
private theorem box21991_9_gram18_run0_eq : (box21991_9_gram16_right.bind (run row21991Orientation.signs 32 0x403190a343a24231429692a343a294a032a04031a3b8b3874296b37543a2428194a032a02130a3b873b8b3874296b37592a390a394a032a0a3b873b8b387a087b37573807320)) = box21991_9_gram18_run0 := by decide +kernel

private def box21991_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram18_run0.bind (run row21991Orientation.signs 3 0x403190a343a2))).map Grid.toRows)
private def box21991_9_gram18_run32 : Option (Grid 12) := box21991_9_gram18_run32Rows.map Grid.ofRows
private theorem box21991_9_gram18_run32_eq : (box21991_9_gram18_run0.bind (run row21991Orientation.signs 3 0x403190a343a2)) = box21991_9_gram18_run32 := by decide +kernel

private theorem box21991_9_gram18_run : box21991_9_gram16_right.bind (run row21991Orientation.signs 35 0x403190a343a24231429692a343a294a032a04031a3b8b3874296b37543a2428194a032a02130a3b873b8b3874296b37592a390a394a032a0a3b873b8b387a087b37573807320) = box21991_9_gram18_run32 :=
  run_from_eq row21991Orientation.signs 32 3 0x403190a343a24231429692a343a294a032a04031a3b8b3874296b37543a2428194a032a02130a3b873b8b3874296b37592a390a394a032a0a3b873b8b387a087b37573807320 box21991_9_gram18_run0_eq (box21991_9_gram18_run32_eq)

private def box21991_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram18_run32 0 0 0 8 (193476228280752) false).map Grid.toRows)
private def box21991_9_gram18_left : Option (Grid 12) := box21991_9_gram18_leftRows.map Grid.ofRows
private theorem box21991_9_gram18_left_eq : splitChild? row21991Orientation.signs box21991_9_gram18_run32 0 0 0 8 (193476228280752) false = box21991_9_gram18_left := by decide +kernel

private def box21991_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_9_gram18_run32 0 0 0 8 (193476228280752) true).map Grid.toRows)
private def box21991_9_gram18_right : Option (Grid 12) := box21991_9_gram18_rightRows.map Grid.ofRows
private theorem box21991_9_gram18_right_eq : splitChild? row21991Orientation.signs box21991_9_gram18_run32 0 0 0 8 (193476228280752) true = box21991_9_gram18_right := by decide +kernel

private def box21991_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram18_left.bind (run row21991Orientation.signs 22 0x8241213084ba429692a3b4a094a032a0b490a940a3b8b387a287b087a087b375753294a07380827094608130))).map Grid.toRows)
private def box21991_9_gram19_run0 : Option (Grid 12) := box21991_9_gram19_run0Rows.map Grid.ofRows
private theorem box21991_9_gram19_run0_eq : (box21991_9_gram18_left.bind (run row21991Orientation.signs 22 0x8241213084ba429692a3b4a094a032a0b490a940a3b8b387a287b087a087b375753294a07380827094608130)) = box21991_9_gram19_run0 := by decide +kernel

private theorem box21991_9_gram19_run : box21991_9_gram18_left.bind (run row21991Orientation.signs 22 0x8241213084ba429692a3b4a094a032a0b490a940a3b8b387a287b087a087b375753294a07380827094608130) = box21991_9_gram19_run0 :=
  box21991_9_gram19_run0_eq

def box21991_9_gram19 : Tree 12 := .close 22 0x8241213084ba429692a3b4a094a032a0b490a940a3b8b387a287b087a087b375753294a07380827094608130
private theorem box21991_9_gram19_checked : box21991_9_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box21991_9_gram19_run (by decide +kernel)

private def box21991_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_9_gram18_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_9_gram20_run0 : Option (Grid 12) := box21991_9_gram20_run0Rows.map Grid.ofRows
private theorem box21991_9_gram20_run0_eq : (box21991_9_gram18_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_9_gram20_run0 := by decide +kernel

private theorem box21991_9_gram20_run : box21991_9_gram18_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_9_gram20_run0 :=
  box21991_9_gram20_run0_eq

def box21991_9_gram20 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_9_gram20_checked : box21991_9_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box21991_9_gram20_run (by decide +kernel)

def box21991_9_gram18 : Tree 12 := .split 35 0x403190a343a24231429692a343a294a032a04031a3b8b3874296b37543a2428194a032a02130a3b873b8b3874296b37592a390a394a032a0a3b873b8b387a087b37573807320 0 8 (193476228280752) box21991_9_gram19 box21991_9_gram20
private theorem box21991_9_gram18_checked : box21991_9_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram18_run box21991_9_gram18_left_eq box21991_9_gram18_right_eq box21991_9_gram19_checked box21991_9_gram20_checked

def box21991_9_gram16 : Tree 12 := .split 9 0xb690a28790a382a7a287b087a087b0838230 0 7 (189112887621532) box21991_9_gram17 box21991_9_gram18
private theorem box21991_9_gram16_checked : box21991_9_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram16_run box21991_9_gram16_left_eq box21991_9_gram16_right_eq box21991_9_gram17_checked box21991_9_gram18_checked

def box21991_9_gram12 : Tree 12 := .split 2 0xb6a9b375 0 8 (179100778446730) box21991_9_gram13 box21991_9_gram16
private theorem box21991_9_gram12_checked : box21991_9_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram12_run box21991_9_gram12_left_eq box21991_9_gram12_right_eq box21991_9_gram13_checked box21991_9_gram16_checked

def box21991_9_gram10 : Tree 12 := .split 0 0x0 0 7 (170374097128290) box21991_9_gram11 box21991_9_gram12
private theorem box21991_9_gram10_checked : box21991_9_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram10_run box21991_9_gram10_left_eq box21991_9_gram10_right_eq box21991_9_gram11_checked box21991_9_gram12_checked

def box21991_9_gram4 : Tree 12 := .split 3 0x321082a7a273 0 8 (150349878778687) box21991_9_gram5 box21991_9_gram10
private theorem box21991_9_gram4_checked : box21991_9_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_9_gram4_run box21991_9_gram4_left_eq box21991_9_gram4_right_eq box21991_9_gram5_checked box21991_9_gram10_checked

def box21991_9_gram0 : Tree 12 := .split 18 0x21538051502121303210738597a321532130321097ba85b7a2b773852153946021303210 0 7 (132896516141806) box21991_9_gram1 box21991_9_gram4
private theorem box21991_9_gram0_checked : box21991_9_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_9_start = true :=
  Tree.checkToFrom_split_eq box21991_9_gram0_run box21991_9_gram0_left_eq box21991_9_gram0_right_eq box21991_9_gram1_checked box21991_9_gram4_checked

def box21991_9 : CoherenceTree 12 := .box box21991_9_gram0

theorem box21991_9_checked : box21991_9.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21991_9_gram0)
    box21991_9_start_eq box21991_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

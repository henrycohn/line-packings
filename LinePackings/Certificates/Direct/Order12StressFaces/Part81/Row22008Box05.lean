module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22008_5_start : Option (Grid 12) := box22008_5_startRows.map Grid.ofRows
private theorem box22008_5_start_eq : (some (angleStart row22008Pattern row22008Cuts (206373934487043, 206743370393976))) = box22008_5_start := by decide +kernel

private def box22008_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_start.bind (run row22008Orientation.signs 17 0x213032108051502121303210b375a753215321303210a59773857185709421539460))).map Grid.toRows)
private def box22008_5_gram0_run0 : Option (Grid 12) := box22008_5_gram0_run0Rows.map Grid.ofRows
private theorem box22008_5_gram0_run0_eq : (box22008_5_start.bind (run row22008Orientation.signs 17 0x213032108051502121303210b375a753215321303210a59773857185709421539460)) = box22008_5_gram0_run0 := by decide +kernel

private theorem box22008_5_gram0_run : box22008_5_start.bind (run row22008Orientation.signs 17 0x213032108051502121303210b375a753215321303210a59773857185709421539460) = box22008_5_gram0_run0 :=
  box22008_5_gram0_run0_eq

private def box22008_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram0_run0 0 0 1 11 (113603775216461) false).map Grid.toRows)
private def box22008_5_gram0_left : Option (Grid 12) := box22008_5_gram0_leftRows.map Grid.ofRows
private theorem box22008_5_gram0_left_eq : splitChild? row22008Orientation.signs box22008_5_gram0_run0 0 0 1 11 (113603775216461) false = box22008_5_gram0_left := by decide +kernel

private def box22008_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram0_run0 0 0 1 11 (113603775216461) true).map Grid.toRows)
private def box22008_5_gram0_right : Option (Grid 12) := box22008_5_gram0_rightRows.map Grid.ofRows
private theorem box22008_5_gram0_right_eq : splitChild? row22008Orientation.signs box22008_5_gram0_run0 0 0 1 11 (113603775216461) true = box22008_5_gram0_right := by decide +kernel

private def box22008_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram0_left.bind (run row22008Orientation.signs 16 0x21303210a5872153213071203210215321303210215321303210215321303210))).map Grid.toRows)
private def box22008_5_gram1_run0 : Option (Grid 12) := box22008_5_gram1_run0Rows.map Grid.ofRows
private theorem box22008_5_gram1_run0_eq : (box22008_5_gram0_left.bind (run row22008Orientation.signs 16 0x21303210a5872153213071203210215321303210215321303210215321303210)) = box22008_5_gram1_run0 := by decide +kernel

private theorem box22008_5_gram1_run : box22008_5_gram0_left.bind (run row22008Orientation.signs 16 0x21303210a5872153213071203210215321303210215321303210215321303210) = box22008_5_gram1_run0 :=
  box22008_5_gram1_run0_eq

private def box22008_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram1_run0 0 0 3 11 (-138075851695959) false).map Grid.toRows)
private def box22008_5_gram1_left : Option (Grid 12) := box22008_5_gram1_leftRows.map Grid.ofRows
private theorem box22008_5_gram1_left_eq : splitChild? row22008Orientation.signs box22008_5_gram1_run0 0 0 3 11 (-138075851695959) false = box22008_5_gram1_left := by decide +kernel

private def box22008_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram1_run0 0 0 3 11 (-138075851695959) true).map Grid.toRows)
private def box22008_5_gram1_right : Option (Grid 12) := box22008_5_gram1_rightRows.map Grid.ofRows
private theorem box22008_5_gram1_right_eq : splitChild? row22008Orientation.signs box22008_5_gram1_run0 0 0 3 11 (-138075851695959) true = box22008_5_gram1_right := by decide +kernel

private def box22008_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183))).map Grid.toRows)
private def box22008_5_gram2_run0 : Option (Grid 12) := box22008_5_gram2_run0Rows.map Grid.ofRows
private theorem box22008_5_gram2_run0_eq : (box22008_5_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183)) = box22008_5_gram2_run0 := by decide +kernel

private theorem box22008_5_gram2_run : box22008_5_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183) = box22008_5_gram2_run0 :=
  box22008_5_gram2_run0_eq

private def box22008_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram2_run0 0 0 1 11 (63663762404966) false).map Grid.toRows)
private def box22008_5_gram2_left : Option (Grid 12) := box22008_5_gram2_leftRows.map Grid.ofRows
private theorem box22008_5_gram2_left_eq : splitChild? row22008Orientation.signs box22008_5_gram2_run0 0 0 1 11 (63663762404966) false = box22008_5_gram2_left := by decide +kernel

private def box22008_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram2_run0 0 0 1 11 (63663762404966) true).map Grid.toRows)
private def box22008_5_gram2_right : Option (Grid 12) := box22008_5_gram2_rightRows.map Grid.ofRows
private theorem box22008_5_gram2_right_eq : splitChild? row22008Orientation.signs box22008_5_gram2_run0 0 0 1 11 (63663762404966) true = box22008_5_gram2_right := by decide +kernel

private def box22008_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251))).map Grid.toRows)
private def box22008_5_gram3_run0 : Option (Grid 12) := box22008_5_gram3_run0Rows.map Grid.ofRows
private theorem box22008_5_gram3_run0_eq : (box22008_5_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251)) = box22008_5_gram3_run0 := by decide +kernel

private theorem box22008_5_gram3_run : box22008_5_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251) = box22008_5_gram3_run0 :=
  box22008_5_gram3_run0_eq

private def box22008_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram3_run0 0 0 3 11 (-172409611044968) false).map Grid.toRows)
private def box22008_5_gram3_left : Option (Grid 12) := box22008_5_gram3_leftRows.map Grid.ofRows
private theorem box22008_5_gram3_left_eq : splitChild? row22008Orientation.signs box22008_5_gram3_run0 0 0 3 11 (-172409611044968) false = box22008_5_gram3_left := by decide +kernel

private def box22008_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram3_run0 0 0 3 11 (-172409611044968) true).map Grid.toRows)
private def box22008_5_gram3_right : Option (Grid 12) := box22008_5_gram3_rightRows.map Grid.ofRows
private theorem box22008_5_gram3_right_eq : splitChild? row22008Orientation.signs box22008_5_gram3_run0 0 0 3 11 (-172409611044968) true = box22008_5_gram3_right := by decide +kernel

private def box22008_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram3_left.bind (run row22008Orientation.signs 19 0xb731713073b970b9b7a8b3977385a783a753753253b1b031321073b9a3b87385b183215353b1))).map Grid.toRows)
private def box22008_5_gram4_run0 : Option (Grid 12) := box22008_5_gram4_run0Rows.map Grid.ofRows
private theorem box22008_5_gram4_run0_eq : (box22008_5_gram3_left.bind (run row22008Orientation.signs 19 0xb731713073b970b9b7a8b3977385a783a753753253b1b031321073b9a3b87385b183215353b1)) = box22008_5_gram4_run0 := by decide +kernel

private theorem box22008_5_gram4_run : box22008_5_gram3_left.bind (run row22008Orientation.signs 19 0xb731713073b970b9b7a8b3977385a783a753753253b1b031321073b9a3b87385b183215353b1) = box22008_5_gram4_run0 :=
  box22008_5_gram4_run0_eq

def box22008_5_gram4 : Tree 12 := .close 19 0xb731713073b970b9b7a8b3977385a783a753753253b1b031321073b9a3b87385b183215353b1
private theorem box22008_5_gram4_checked : box22008_5_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram4_run (by decide +kernel)

private def box22008_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram3_right.bind (run row22008Orientation.signs 5 0x98a3a2537153a3b8b083))).map Grid.toRows)
private def box22008_5_gram5_run0 : Option (Grid 12) := box22008_5_gram5_run0Rows.map Grid.ofRows
private theorem box22008_5_gram5_run0_eq : (box22008_5_gram3_right.bind (run row22008Orientation.signs 5 0x98a3a2537153a3b8b083)) = box22008_5_gram5_run0 := by decide +kernel

private theorem box22008_5_gram5_run : box22008_5_gram3_right.bind (run row22008Orientation.signs 5 0x98a3a2537153a3b8b083) = box22008_5_gram5_run0 :=
  box22008_5_gram5_run0_eq

private def box22008_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram5_run0 0 0 1 11 (42405181938873) false).map Grid.toRows)
private def box22008_5_gram5_left : Option (Grid 12) := box22008_5_gram5_leftRows.map Grid.ofRows
private theorem box22008_5_gram5_left_eq : splitChild? row22008Orientation.signs box22008_5_gram5_run0 0 0 1 11 (42405181938873) false = box22008_5_gram5_left := by decide +kernel

private def box22008_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram5_run0 0 0 1 11 (42405181938873) true).map Grid.toRows)
private def box22008_5_gram5_right : Option (Grid 12) := box22008_5_gram5_rightRows.map Grid.ofRows
private theorem box22008_5_gram5_right_eq : splitChild? row22008Orientation.signs box22008_5_gram5_run0 0 0 1 11 (42405181938873) true = box22008_5_gram5_right := by decide +kernel

private def box22008_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram5_left.bind (run row22008Orientation.signs 32 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243914343a2a5b1a0b14031432121307120321043b8a2b5a1b421a4b08343a2a5b184b170b1b4a18051712084baa1b8a2b5a1b581b571b5a5b170b1b451b251b031))).map Grid.toRows)
private def box22008_5_gram6_run0 : Option (Grid 12) := box22008_5_gram6_run0Rows.map Grid.ofRows
private theorem box22008_5_gram6_run0_eq : (box22008_5_gram5_left.bind (run row22008Orientation.signs 32 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243914343a2a5b1a0b14031432121307120321043b8a2b5a1b421a4b08343a2a5b184b170b1b4a18051712084baa1b8a2b5a1b581b571b5a5b170b1b451b251b031)) = box22008_5_gram6_run0 := by decide +kernel

private def box22008_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram6_run0.bind (run row22008Orientation.signs 22 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243))).map Grid.toRows)
private def box22008_5_gram6_run32 : Option (Grid 12) := box22008_5_gram6_run32Rows.map Grid.ofRows
private theorem box22008_5_gram6_run32_eq : (box22008_5_gram6_run0.bind (run row22008Orientation.signs 22 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243)) = box22008_5_gram6_run32 := by decide +kernel

private theorem box22008_5_gram6_run : box22008_5_gram5_left.bind (run row22008Orientation.signs 54 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243914343a2a5b1a0b14031432121307120321043b8a2b5a1b421a4b08343a2a5b184b170b1b4a18051712084baa1b8a2b5a1b581b571b5a5b170b1b451b251b031) = box22008_5_gram6_run32 :=
  run_from_eq row22008Orientation.signs 32 22 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243914343a2a5b1a0b14031432121307120321043b8a2b5a1b421a4b08343a2a5b184b170b1b4a18051712084baa1b8a2b5a1b581b571b5a5b170b1b451b251b031 box22008_5_gram6_run0_eq (box22008_5_gram6_run32_eq)

def box22008_5_gram6 : Tree 12 := .close 54 0xa194a16461b094a0b690a6909460a094b0a390a3a042a05194314031432194602130321091b721a4a253a243914343a2a5b1a0b14031432121307120321043b8a2b5a1b421a4b08343a2a5b184b170b1b4a18051712084baa1b8a2b5a1b581b571b5a5b170b1b451b251b031
private theorem box22008_5_gram6_checked : box22008_5_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram6_run (by decide +kernel)

private def box22008_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram5_right.bind (run row22008Orientation.signs 3 0xa273a7b5b031))).map Grid.toRows)
private def box22008_5_gram7_run0 : Option (Grid 12) := box22008_5_gram7_run0Rows.map Grid.ofRows
private theorem box22008_5_gram7_run0_eq : (box22008_5_gram5_right.bind (run row22008Orientation.signs 3 0xa273a7b5b031)) = box22008_5_gram7_run0 := by decide +kernel

private theorem box22008_5_gram7_run : box22008_5_gram5_right.bind (run row22008Orientation.signs 3 0xa273a7b5b031) = box22008_5_gram7_run0 :=
  box22008_5_gram7_run0_eq

private def box22008_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram7_run0 0 0 3 11 (-155242731370464) false).map Grid.toRows)
private def box22008_5_gram7_left : Option (Grid 12) := box22008_5_gram7_leftRows.map Grid.ofRows
private theorem box22008_5_gram7_left_eq : splitChild? row22008Orientation.signs box22008_5_gram7_run0 0 0 3 11 (-155242731370464) false = box22008_5_gram7_left := by decide +kernel

private def box22008_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram7_run0 0 0 3 11 (-155242731370464) true).map Grid.toRows)
private def box22008_5_gram7_right : Option (Grid 12) := box22008_5_gram7_rightRows.map Grid.ofRows
private theorem box22008_5_gram7_right_eq : splitChild? row22008Orientation.signs box22008_5_gram7_run0 0 0 3 11 (-155242731370464) true = box22008_5_gram7_right := by decide +kernel

private def box22008_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram7_left.bind (run row22008Orientation.signs 27 0xa094906494a390a3a0838073a04343a24031432143b094a02130321073b9a9b8a3b8a098738598b3a0b380b3a253215343a253b1b031))).map Grid.toRows)
private def box22008_5_gram8_run0 : Option (Grid 12) := box22008_5_gram8_run0Rows.map Grid.ofRows
private theorem box22008_5_gram8_run0_eq : (box22008_5_gram7_left.bind (run row22008Orientation.signs 27 0xa094906494a390a3a0838073a04343a24031432143b094a02130321073b9a9b8a3b8a098738598b3a0b380b3a253215343a253b1b031)) = box22008_5_gram8_run0 := by decide +kernel

private theorem box22008_5_gram8_run : box22008_5_gram7_left.bind (run row22008Orientation.signs 27 0xa094906494a390a3a0838073a04343a24031432143b094a02130321073b9a9b8a3b8a098738598b3a0b380b3a253215343a253b1b031) = box22008_5_gram8_run0 :=
  box22008_5_gram8_run0_eq

def box22008_5_gram8 : Tree 12 := .close 27 0xa094906494a390a3a0838073a04343a24031432143b094a02130321073b9a9b8a3b8a098738598b3a0b380b3a253215343a253b1b031
private theorem box22008_5_gram8_checked : box22008_5_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram8_run (by decide +kernel)

private def box22008_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram7_right.bind (run row22008Orientation.signs 32 0x21a4a273a25343a270322130321021a4a273a2532130321021a4a2532130321021a4a253b6902130321021a4b0839083a2538051a9b8a1b898a3a1938193918373b9a9b8a3b898b391b3a0b3))).map Grid.toRows)
private def box22008_5_gram9_run0 : Option (Grid 12) := box22008_5_gram9_run0Rows.map Grid.ofRows
private theorem box22008_5_gram9_run0_eq : (box22008_5_gram7_right.bind (run row22008Orientation.signs 32 0x21a4a273a25343a270322130321021a4a273a2532130321021a4a2532130321021a4a253b6902130321021a4b0839083a2538051a9b8a1b898a3a1938193918373b9a9b8a3b898b391b3a0b3)) = box22008_5_gram9_run0 := by decide +kernel

private def box22008_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram9_run0.bind (run row22008Orientation.signs 6 0x21a4a273a25343a270322130))).map Grid.toRows)
private def box22008_5_gram9_run32 : Option (Grid 12) := box22008_5_gram9_run32Rows.map Grid.ofRows
private theorem box22008_5_gram9_run32_eq : (box22008_5_gram9_run0.bind (run row22008Orientation.signs 6 0x21a4a273a25343a270322130)) = box22008_5_gram9_run32 := by decide +kernel

private theorem box22008_5_gram9_run : box22008_5_gram7_right.bind (run row22008Orientation.signs 38 0x21a4a273a25343a270322130321021a4a273a2532130321021a4a2532130321021a4a253b6902130321021a4b0839083a2538051a9b8a1b898a3a1938193918373b9a9b8a3b898b391b3a0b3) = box22008_5_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x21a4a273a25343a270322130321021a4a273a2532130321021a4a2532130321021a4a253b6902130321021a4b0839083a2538051a9b8a1b898a3a1938193918373b9a9b8a3b898b391b3a0b3 box22008_5_gram9_run0_eq (box22008_5_gram9_run32_eq)

private def box22008_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram9_run32 0 0 1 11 (53034472171919) false).map Grid.toRows)
private def box22008_5_gram9_left : Option (Grid 12) := box22008_5_gram9_leftRows.map Grid.ofRows
private theorem box22008_5_gram9_left_eq : splitChild? row22008Orientation.signs box22008_5_gram9_run32 0 0 1 11 (53034472171919) false = box22008_5_gram9_left := by decide +kernel

private def box22008_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram9_run32 0 0 1 11 (53034472171919) true).map Grid.toRows)
private def box22008_5_gram9_right : Option (Grid 12) := box22008_5_gram9_rightRows.map Grid.ofRows
private theorem box22008_5_gram9_right_eq : splitChild? row22008Orientation.signs box22008_5_gram9_run32 0 0 1 11 (53034472171919) true = box22008_5_gram9_right := by decide +kernel

private def box22008_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram9_left.bind (run row22008Orientation.signs 32 0xa94343a2439194319460321091a421a4a164a693908380b140b1b4a1943161b0b690946021306310a1b891b761a4a164a693b0839083a273a25343a2637280b1b03161b071203210))).map Grid.toRows)
private def box22008_5_gram10_run0 : Option (Grid 12) := box22008_5_gram10_run0Rows.map Grid.ofRows
private theorem box22008_5_gram10_run0_eq : (box22008_5_gram9_left.bind (run row22008Orientation.signs 32 0xa94343a2439194319460321091a421a4a164a693908380b140b1b4a1943161b0b690946021306310a1b891b761a4a164a693b0839083a273a25343a2637280b1b03161b071203210)) = box22008_5_gram10_run0 := by decide +kernel

private def box22008_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram10_run0.bind (run row22008Orientation.signs 4 0xa94343a243919431))).map Grid.toRows)
private def box22008_5_gram10_run32 : Option (Grid 12) := box22008_5_gram10_run32Rows.map Grid.ofRows
private theorem box22008_5_gram10_run32_eq : (box22008_5_gram10_run0.bind (run row22008Orientation.signs 4 0xa94343a243919431)) = box22008_5_gram10_run32 := by decide +kernel

private theorem box22008_5_gram10_run : box22008_5_gram9_left.bind (run row22008Orientation.signs 36 0xa94343a2439194319460321091a421a4a164a693908380b140b1b4a1943161b0b690946021306310a1b891b761a4a164a693b0839083a273a25343a2637280b1b03161b071203210) = box22008_5_gram10_run32 :=
  run_from_eq row22008Orientation.signs 32 4 0xa94343a2439194319460321091a421a4a164a693908380b140b1b4a1943161b0b690946021306310a1b891b761a4a164a693b0839083a273a25343a2637280b1b03161b071203210 box22008_5_gram10_run0_eq (box22008_5_gram10_run32_eq)

def box22008_5_gram10 : Tree 12 := .close 36 0xa94343a2439194319460321091a421a4a164a693908380b140b1b4a1943161b0b690946021306310a1b891b761a4a164a693b0839083a273a25343a2637280b1b03161b071203210
private theorem box22008_5_gram10_checked : box22008_5_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram10_run (by decide +kernel)

private def box22008_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram9_right.bind (run row22008Orientation.signs 32 0x804343a240b184914391b48194819460321084ba80a9b4a891a421a4a094a164a064a08390838491a64161b0b690b4909460a1b861a491b380b384a3a693b0839083637280b19431b0313210))).map Grid.toRows)
private def box22008_5_gram11_run0 : Option (Grid 12) := box22008_5_gram11_run0Rows.map Grid.ofRows
private theorem box22008_5_gram11_run0_eq : (box22008_5_gram9_right.bind (run row22008Orientation.signs 32 0x804343a240b184914391b48194819460321084ba80a9b4a891a421a4a094a164a064a08390838491a64161b0b690b4909460a1b861a491b380b384a3a693b0839083637280b19431b0313210)) = box22008_5_gram11_run0 := by decide +kernel

private def box22008_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram11_run0.bind (run row22008Orientation.signs 6 0x804343a240b184914391b481))).map Grid.toRows)
private def box22008_5_gram11_run32 : Option (Grid 12) := box22008_5_gram11_run32Rows.map Grid.ofRows
private theorem box22008_5_gram11_run32_eq : (box22008_5_gram11_run0.bind (run row22008Orientation.signs 6 0x804343a240b184914391b481)) = box22008_5_gram11_run32 := by decide +kernel

private theorem box22008_5_gram11_run : box22008_5_gram9_right.bind (run row22008Orientation.signs 38 0x804343a240b184914391b48194819460321084ba80a9b4a891a421a4a094a164a064a08390838491a64161b0b690b4909460a1b861a491b380b384a3a693b0839083637280b19431b0313210) = box22008_5_gram11_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x804343a240b184914391b48194819460321084ba80a9b4a891a421a4a094a164a064a08390838491a64161b0b690b4909460a1b861a491b380b384a3a693b0839083637280b19431b0313210 box22008_5_gram11_run0_eq (box22008_5_gram11_run32_eq)

def box22008_5_gram11 : Tree 12 := .close 38 0x804343a240b184914391b48194819460321084ba80a9b4a891a421a4a094a164a064a08390838491a64161b0b690b4909460a1b861a491b380b384a3a693b0839083637280b19431b0313210
private theorem box22008_5_gram11_checked : box22008_5_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram11_run (by decide +kernel)

def box22008_5_gram9 : Tree 12 := .split 38 0x21a4a273a25343a270322130321021a4a273a2532130321021a4a2532130321021a4a253b6902130321021a4b0839083a2538051a9b8a1b898a3a1938193918373b9a9b8a3b898b391b3a0b3 1 11 (53034472171919) box22008_5_gram10 box22008_5_gram11
private theorem box22008_5_gram9_checked : box22008_5_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram9_run box22008_5_gram9_left_eq box22008_5_gram9_right_eq box22008_5_gram10_checked box22008_5_gram11_checked

def box22008_5_gram7 : Tree 12 := .split 3 0xa273a7b5b031 3 11 (-155242731370464) box22008_5_gram8 box22008_5_gram9
private theorem box22008_5_gram7_checked : box22008_5_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram7_run box22008_5_gram7_left_eq box22008_5_gram7_right_eq box22008_5_gram8_checked box22008_5_gram9_checked

def box22008_5_gram5 : Tree 12 := .split 5 0x98a3a2537153a3b8b083 1 11 (42405181938873) box22008_5_gram6 box22008_5_gram7
private theorem box22008_5_gram5_checked : box22008_5_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram5_run box22008_5_gram5_left_eq box22008_5_gram5_right_eq box22008_5_gram6_checked box22008_5_gram7_checked

def box22008_5_gram3 : Tree 12 := .split 4 0xa5b1a1b8a2b5b251 3 11 (-172409611044968) box22008_5_gram4 box22008_5_gram5
private theorem box22008_5_gram3_checked : box22008_5_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram3_run box22008_5_gram3_left_eq box22008_5_gram3_right_eq box22008_5_gram4_checked box22008_5_gram5_checked

private def box22008_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram2_right.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b4902130321073b9a7b873b8b17598b391b371b32153b3715371b731b0312130321073b9a7b5b17571b3b0832153b3715371b73173b971b3b37173b971b571b3b381))).map Grid.toRows)
private def box22008_5_gram12_run0 : Option (Grid 12) := box22008_5_gram12_run0Rows.map Grid.ofRows
private theorem box22008_5_gram12_run0_eq : (box22008_5_gram2_right.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b4902130321073b9a7b873b8b17598b391b371b32153b3715371b731b0312130321073b9a7b5b17571b3b0832153b3715371b73173b971b3b37173b971b571b3b381)) = box22008_5_gram12_run0 := by decide +kernel

private def box22008_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram12_run0.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b490))).map Grid.toRows)
private def box22008_5_gram12_run32 : Option (Grid 12) := box22008_5_gram12_run32Rows.map Grid.ofRows
private theorem box22008_5_gram12_run32_eq : (box22008_5_gram12_run0.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b490)) = box22008_5_gram12_run32 := by decide +kernel

private def box22008_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram12_run32.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9))).map Grid.toRows)
private def box22008_5_gram12_run64 : Option (Grid 12) := box22008_5_gram12_run64Rows.map Grid.ofRows
private theorem box22008_5_gram12_run64_eq : (box22008_5_gram12_run32.bind (run row22008Orientation.signs 32 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9)) = box22008_5_gram12_run64 := by decide +kernel

private def box22008_5_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram12_run64.bind (run row22008Orientation.signs 19 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8))).map Grid.toRows)
private def box22008_5_gram12_run96 : Option (Grid 12) := box22008_5_gram12_run96Rows.map Grid.ofRows
private theorem box22008_5_gram12_run96_eq : (box22008_5_gram12_run64.bind (run row22008Orientation.signs 19 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8)) = box22008_5_gram12_run96 := by decide +kernel

private theorem box22008_5_gram12_run : box22008_5_gram2_right.bind (run row22008Orientation.signs 115 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b4902130321073b9a7b873b8b17598b391b371b32153b3715371b731b0312130321073b9a7b5b17571b3b0832153b3715371b73173b971b3b37173b971b571b3b381) = box22008_5_gram12_run96 :=
  run_from_eq row22008Orientation.signs 32 83 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b4902130321073b9a7b873b8b17598b391b371b32153b3715371b731b0312130321073b9a7b5b17571b3b0832153b3715371b73173b971b3b37173b971b571b3b381 box22008_5_gram12_run0_eq (run_from_eq row22008Orientation.signs 32 51 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b490 box22008_5_gram12_run32_eq (run_from_eq row22008Orientation.signs 32 19 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9 box22008_5_gram12_run64_eq (box22008_5_gram12_run96_eq)))

def box22008_5_gram12 : Tree 12 := .close 115 0xa294926494a392a342a3a253a24343a2a5b153b194815371432194602130321084baa9b8a3b8a1b8b4a871b5b175a16498b371b321b3a69381939083a273b173a25363726172753253b184914391809140919871b371b271b731b49094602130321084ba73b9a9b8a3b873b8b17598b391b371b321b3819391839083a27380919871b371b271b7312130321073b973b8b17598b391b371b321b381939183b371b271b731b4902130321073b9a7b873b8b17598b391b371b32153b3715371b731b0312130321073b9a7b5b17571b3b0832153b3715371b73173b971b3b37173b971b571b3b381
private theorem box22008_5_gram12_checked : box22008_5_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram12_run (by decide +kernel)

def box22008_5_gram2 : Tree 12 := .split 2 0x73b9b183 1 11 (63663762404966) box22008_5_gram3 box22008_5_gram12
private theorem box22008_5_gram2_checked : box22008_5_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram2_run box22008_5_gram2_left_eq box22008_5_gram2_right_eq box22008_5_gram3_checked box22008_5_gram12_checked

private def box22008_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram1_right.bind (run row22008Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box22008_5_gram13_run0 : Option (Grid 12) := box22008_5_gram13_run0Rows.map Grid.ofRows
private theorem box22008_5_gram13_run0_eq : (box22008_5_gram1_right.bind (run row22008Orientation.signs 1 0x73b8)) = box22008_5_gram13_run0 := by decide +kernel

private theorem box22008_5_gram13_run : box22008_5_gram1_right.bind (run row22008Orientation.signs 1 0x73b8) = box22008_5_gram13_run0 :=
  box22008_5_gram13_run0_eq

private def box22008_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram13_run0 0 0 1 11 (67375188344620) false).map Grid.toRows)
private def box22008_5_gram13_left : Option (Grid 12) := box22008_5_gram13_leftRows.map Grid.ofRows
private theorem box22008_5_gram13_left_eq : splitChild? row22008Orientation.signs box22008_5_gram13_run0 0 0 1 11 (67375188344620) false = box22008_5_gram13_left := by decide +kernel

private def box22008_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram13_run0 0 0 1 11 (67375188344620) true).map Grid.toRows)
private def box22008_5_gram13_right : Option (Grid 12) := box22008_5_gram13_rightRows.map Grid.ofRows
private theorem box22008_5_gram13_right_eq : splitChild? row22008Orientation.signs box22008_5_gram13_run0 0 0 1 11 (67375188344620) true = box22008_5_gram13_right := by decide +kernel

private def box22008_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram13_left.bind (run row22008Orientation.signs 2 0xa2b5b251))).map Grid.toRows)
private def box22008_5_gram14_run0 : Option (Grid 12) := box22008_5_gram14_run0Rows.map Grid.ofRows
private theorem box22008_5_gram14_run0_eq : (box22008_5_gram13_left.bind (run row22008Orientation.signs 2 0xa2b5b251)) = box22008_5_gram14_run0 := by decide +kernel

private theorem box22008_5_gram14_run : box22008_5_gram13_left.bind (run row22008Orientation.signs 2 0xa2b5b251) = box22008_5_gram14_run0 :=
  box22008_5_gram14_run0_eq

private def box22008_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram14_run0 0 0 3 11 (-105759707220299) false).map Grid.toRows)
private def box22008_5_gram14_left : Option (Grid 12) := box22008_5_gram14_leftRows.map Grid.ofRows
private theorem box22008_5_gram14_left_eq : splitChild? row22008Orientation.signs box22008_5_gram14_run0 0 0 3 11 (-105759707220299) false = box22008_5_gram14_left := by decide +kernel

private def box22008_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram14_run0 0 0 3 11 (-105759707220299) true).map Grid.toRows)
private def box22008_5_gram14_right : Option (Grid 12) := box22008_5_gram14_rightRows.map Grid.ofRows
private theorem box22008_5_gram14_right_eq : splitChild? row22008Orientation.signs box22008_5_gram14_run0 0 0 3 11 (-105759707220299) true = box22008_5_gram14_right := by decide +kernel

private def box22008_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram14_left.bind (run row22008Orientation.signs 12 0x915343a2946095a39083a273a253a3b8a58798b3a7b3b083))).map Grid.toRows)
private def box22008_5_gram15_run0 : Option (Grid 12) := box22008_5_gram15_run0Rows.map Grid.ofRows
private theorem box22008_5_gram15_run0_eq : (box22008_5_gram14_left.bind (run row22008Orientation.signs 12 0x915343a2946095a39083a273a253a3b8a58798b3a7b3b083)) = box22008_5_gram15_run0 := by decide +kernel

private theorem box22008_5_gram15_run : box22008_5_gram14_left.bind (run row22008Orientation.signs 12 0x915343a2946095a39083a273a253a3b8a58798b3a7b3b083) = box22008_5_gram15_run0 :=
  box22008_5_gram15_run0_eq

private def box22008_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram15_run0 0 0 1 11 (44260894908700) false).map Grid.toRows)
private def box22008_5_gram15_left : Option (Grid 12) := box22008_5_gram15_leftRows.map Grid.ofRows
private theorem box22008_5_gram15_left_eq : splitChild? row22008Orientation.signs box22008_5_gram15_run0 0 0 1 11 (44260894908700) false = box22008_5_gram15_left := by decide +kernel

private def box22008_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram15_run0 0 0 1 11 (44260894908700) true).map Grid.toRows)
private def box22008_5_gram15_right : Option (Grid 12) := box22008_5_gram15_rightRows.map Grid.ofRows
private theorem box22008_5_gram15_right_eq : splitChild? row22008Orientation.signs box22008_5_gram15_run0 0 0 1 11 (44260894908700) true = box22008_5_gram15_right := by decide +kernel

private def box22008_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram15_left.bind (run row22008Orientation.signs 25 0xa432432121303210429621a492a3a193a253a243914343a2439194313210a2b521a491b3a5b1a1b891b7a1b571b571b3b251))).map Grid.toRows)
private def box22008_5_gram16_run0 : Option (Grid 12) := box22008_5_gram16_run0Rows.map Grid.ofRows
private theorem box22008_5_gram16_run0_eq : (box22008_5_gram15_left.bind (run row22008Orientation.signs 25 0xa432432121303210429621a492a3a193a253a243914343a2439194313210a2b521a491b3a5b1a1b891b7a1b571b571b3b251)) = box22008_5_gram16_run0 := by decide +kernel

private theorem box22008_5_gram16_run : box22008_5_gram15_left.bind (run row22008Orientation.signs 25 0xa432432121303210429621a492a3a193a253a243914343a2439194313210a2b521a491b3a5b1a1b891b7a1b571b571b3b251) = box22008_5_gram16_run0 :=
  box22008_5_gram16_run0_eq

def box22008_5_gram16 : Tree 12 := .close 25 0xa432432121303210429621a492a3a193a253a243914343a2439194313210a2b521a491b3a5b1a1b891b7a1b571b571b3b251
private theorem box22008_5_gram16_checked : box22008_5_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram16_run (by decide +kernel)

private def box22008_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram15_right.bind (run row22008Orientation.signs 3 0x21a4a1b8b051))).map Grid.toRows)
private def box22008_5_gram17_run0 : Option (Grid 12) := box22008_5_gram17_run0Rows.map Grid.ofRows
private theorem box22008_5_gram17_run0_eq : (box22008_5_gram15_right.bind (run row22008Orientation.signs 3 0x21a4a1b8b051)) = box22008_5_gram17_run0 := by decide +kernel

private theorem box22008_5_gram17_run : box22008_5_gram15_right.bind (run row22008Orientation.signs 3 0x21a4a1b8b051) = box22008_5_gram17_run0 :=
  box22008_5_gram17_run0_eq

private def box22008_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram17_run0 0 0 3 11 (-121917779458129) false).map Grid.toRows)
private def box22008_5_gram17_left : Option (Grid 12) := box22008_5_gram17_leftRows.map Grid.ofRows
private theorem box22008_5_gram17_left_eq : splitChild? row22008Orientation.signs box22008_5_gram17_run0 0 0 3 11 (-121917779458129) false = box22008_5_gram17_left := by decide +kernel

private def box22008_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram17_run0 0 0 3 11 (-121917779458129) true).map Grid.toRows)
private def box22008_5_gram17_right : Option (Grid 12) := box22008_5_gram17_rightRows.map Grid.ofRows
private theorem box22008_5_gram17_right_eq : splitChild? row22008Orientation.signs box22008_5_gram17_run0 0 0 3 11 (-121917779458129) true = box22008_5_gram17_right := by decide +kernel

private def box22008_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram17_left.bind (run row22008Orientation.signs 32 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a421a4a193a25343a294312130321091a421a4a25343a261b0b69094602130321021a491839083a273a25321303210a9b8a3b821a498b391b3b083a25321303210))).map Grid.toRows)
private def box22008_5_gram18_run0 : Option (Grid 12) := box22008_5_gram18_run0Rows.map Grid.ofRows
private theorem box22008_5_gram18_run0_eq : (box22008_5_gram17_left.bind (run row22008Orientation.signs 32 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a421a4a193a25343a294312130321091a421a4a25343a261b0b69094602130321021a491839083a273a25321303210a9b8a3b821a498b391b3b083a25321303210)) = box22008_5_gram18_run0 := by decide +kernel

private def box22008_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram18_run0.bind (run row22008Orientation.signs 18 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a4))).map Grid.toRows)
private def box22008_5_gram18_run32 : Option (Grid 12) := box22008_5_gram18_run32Rows.map Grid.ofRows
private theorem box22008_5_gram18_run32_eq : (box22008_5_gram18_run0.bind (run row22008Orientation.signs 18 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a4)) = box22008_5_gram18_run32 := by decide +kernel

private theorem box22008_5_gram18_run : box22008_5_gram17_left.bind (run row22008Orientation.signs 50 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a421a4a193a25343a294312130321091a421a4a25343a261b0b69094602130321021a491839083a273a25321303210a9b8a3b821a498b391b3b083a25321303210) = box22008_5_gram18_run32 :=
  run_from_eq row22008Orientation.signs 32 18 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a421a4a193a25343a294312130321091a421a4a25343a261b0b69094602130321021a491839083a273a25321303210a9b8a3b821a498b391b3b083a25321303210 box22008_5_gram18_run0_eq (box22008_5_gram18_run32_eq)

def box22008_5_gram18 : Tree 12 := .close 50 0xa94343212130321043a921a4a194a164a693a193a273a2536372943142312130321091a421a4a193a25343a294312130321091a421a4a25343a261b0b69094602130321021a491839083a273a25321303210a9b8a3b821a498b391b3b083a25321303210
private theorem box22008_5_gram18_checked : box22008_5_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram18_run (by decide +kernel)

private def box22008_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram17_right.bind (run row22008Orientation.signs 17 0x906494a3908343a24031432143b0b49021303210a9b8a3b821a498b3a1b380b3b031))).map Grid.toRows)
private def box22008_5_gram19_run0 : Option (Grid 12) := box22008_5_gram19_run0Rows.map Grid.ofRows
private theorem box22008_5_gram19_run0_eq : (box22008_5_gram17_right.bind (run row22008Orientation.signs 17 0x906494a3908343a24031432143b0b49021303210a9b8a3b821a498b3a1b380b3b031)) = box22008_5_gram19_run0 := by decide +kernel

private theorem box22008_5_gram19_run : box22008_5_gram17_right.bind (run row22008Orientation.signs 17 0x906494a3908343a24031432143b0b49021303210a9b8a3b821a498b3a1b380b3b031) = box22008_5_gram19_run0 :=
  box22008_5_gram19_run0_eq

def box22008_5_gram19 : Tree 12 := .close 17 0x906494a3908343a24031432143b0b49021303210a9b8a3b821a498b3a1b380b3b031
private theorem box22008_5_gram19_checked : box22008_5_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram19_run (by decide +kernel)

def box22008_5_gram17 : Tree 12 := .split 3 0x21a4a1b8b051 3 11 (-121917779458129) box22008_5_gram18 box22008_5_gram19
private theorem box22008_5_gram17_checked : box22008_5_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram17_run box22008_5_gram17_left_eq box22008_5_gram17_right_eq box22008_5_gram18_checked box22008_5_gram19_checked

def box22008_5_gram15 : Tree 12 := .split 12 0x915343a2946095a39083a273a253a3b8a58798b3a7b3b083 1 11 (44260894908700) box22008_5_gram16 box22008_5_gram17
private theorem box22008_5_gram15_checked : box22008_5_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram15_run box22008_5_gram15_left_eq box22008_5_gram15_right_eq box22008_5_gram16_checked box22008_5_gram17_checked

private def box22008_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram14_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231))).map Grid.toRows)
private def box22008_5_gram20_run0 : Option (Grid 12) := box22008_5_gram20_run0Rows.map Grid.ofRows
private theorem box22008_5_gram20_run0_eq : (box22008_5_gram14_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231)) = box22008_5_gram20_run0 := by decide +kernel

private theorem box22008_5_gram20_run : box22008_5_gram14_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231) = box22008_5_gram20_run0 :=
  box22008_5_gram20_run0_eq

def box22008_5_gram20 : Tree 12 := .close 5 0x32b5b27575b3b753b231
private theorem box22008_5_gram20_checked : box22008_5_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram20_run (by decide +kernel)

def box22008_5_gram14 : Tree 12 := .split 2 0xa2b5b251 3 11 (-105759707220299) box22008_5_gram15 box22008_5_gram20
private theorem box22008_5_gram14_checked : box22008_5_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram14_run box22008_5_gram14_left_eq box22008_5_gram14_right_eq box22008_5_gram15_checked box22008_5_gram20_checked

private def box22008_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram13_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5))).map Grid.toRows)
private def box22008_5_gram21_run0 : Option (Grid 12) := box22008_5_gram21_run0Rows.map Grid.ofRows
private theorem box22008_5_gram21_run0_eq : (box22008_5_gram13_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5)) = box22008_5_gram21_run0 := by decide +kernel

private theorem box22008_5_gram21_run : box22008_5_gram13_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5) = box22008_5_gram21_run0 :=
  box22008_5_gram21_run0_eq

private def box22008_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram21_run0 0 0 3 11 (-106162234018451) false).map Grid.toRows)
private def box22008_5_gram21_left : Option (Grid 12) := box22008_5_gram21_leftRows.map Grid.ofRows
private theorem box22008_5_gram21_left_eq : splitChild? row22008Orientation.signs box22008_5_gram21_run0 0 0 3 11 (-106162234018451) false = box22008_5_gram21_left := by decide +kernel

private def box22008_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram21_run0 0 0 3 11 (-106162234018451) true).map Grid.toRows)
private def box22008_5_gram21_right : Option (Grid 12) := box22008_5_gram21_rightRows.map Grid.ofRows
private theorem box22008_5_gram21_right_eq : splitChild? row22008Orientation.signs box22008_5_gram21_run0 0 0 3 11 (-106162234018451) true = box22008_5_gram21_right := by decide +kernel

private def box22008_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram21_left.bind (run row22008Orientation.signs 2 0xa273a3b8))).map Grid.toRows)
private def box22008_5_gram22_run0 : Option (Grid 12) := box22008_5_gram22_run0Rows.map Grid.ofRows
private theorem box22008_5_gram22_run0_eq : (box22008_5_gram21_left.bind (run row22008Orientation.signs 2 0xa273a3b8)) = box22008_5_gram22_run0 := by decide +kernel

private theorem box22008_5_gram22_run : box22008_5_gram21_left.bind (run row22008Orientation.signs 2 0xa273a3b8) = box22008_5_gram22_run0 :=
  box22008_5_gram22_run0_eq

private def box22008_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram22_run0 0 0 1 11 (90489481780540) false).map Grid.toRows)
private def box22008_5_gram22_left : Option (Grid 12) := box22008_5_gram22_leftRows.map Grid.ofRows
private theorem box22008_5_gram22_left_eq : splitChild? row22008Orientation.signs box22008_5_gram22_run0 0 0 1 11 (90489481780540) false = box22008_5_gram22_left := by decide +kernel

private def box22008_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram22_run0 0 0 1 11 (90489481780540) true).map Grid.toRows)
private def box22008_5_gram22_right : Option (Grid 12) := box22008_5_gram22_rightRows.map Grid.ofRows
private theorem box22008_5_gram22_right_eq : splitChild? row22008Orientation.signs box22008_5_gram22_run0 0 0 1 11 (90489481780540) true = box22008_5_gram22_right := by decide +kernel

private def box22008_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram22_left.bind (run row22008Orientation.signs 2 0xa1b8b051))).map Grid.toRows)
private def box22008_5_gram23_run0 : Option (Grid 12) := box22008_5_gram23_run0Rows.map Grid.ofRows
private theorem box22008_5_gram23_run0_eq : (box22008_5_gram22_left.bind (run row22008Orientation.signs 2 0xa1b8b051)) = box22008_5_gram23_run0 := by decide +kernel

private theorem box22008_5_gram23_run : box22008_5_gram22_left.bind (run row22008Orientation.signs 2 0xa1b8b051) = box22008_5_gram23_run0 :=
  box22008_5_gram23_run0_eq

private def box22008_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram23_run0 0 0 3 11 (-122119042857205) false).map Grid.toRows)
private def box22008_5_gram23_left : Option (Grid 12) := box22008_5_gram23_leftRows.map Grid.ofRows
private theorem box22008_5_gram23_left_eq : splitChild? row22008Orientation.signs box22008_5_gram23_run0 0 0 3 11 (-122119042857205) false = box22008_5_gram23_left := by decide +kernel

private def box22008_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_5_gram23_run0 0 0 3 11 (-122119042857205) true).map Grid.toRows)
private def box22008_5_gram23_right : Option (Grid 12) := box22008_5_gram23_rightRows.map Grid.ofRows
private theorem box22008_5_gram23_right_eq : splitChild? row22008Orientation.signs box22008_5_gram23_run0 0 0 3 11 (-122119042857205) true = box22008_5_gram23_right := by decide +kernel

private def box22008_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram23_left.bind (run row22008Orientation.signs 23 0x916061b991a461a4a16494a0b690a69061909460a1b8a097a0b381939183a0839083a9b8a3b898b391b380b3b083))).map Grid.toRows)
private def box22008_5_gram24_run0 : Option (Grid 12) := box22008_5_gram24_run0Rows.map Grid.ofRows
private theorem box22008_5_gram24_run0_eq : (box22008_5_gram23_left.bind (run row22008Orientation.signs 23 0x916061b991a461a4a16494a0b690a69061909460a1b8a097a0b381939183a0839083a9b8a3b898b391b380b3b083)) = box22008_5_gram24_run0 := by decide +kernel

private theorem box22008_5_gram24_run : box22008_5_gram23_left.bind (run row22008Orientation.signs 23 0x916061b991a461a4a16494a0b690a69061909460a1b8a097a0b381939183a0839083a9b8a3b898b391b380b3b083) = box22008_5_gram24_run0 :=
  box22008_5_gram24_run0_eq

def box22008_5_gram24 : Tree 12 := .close 23 0x916061b991a461a4a16494a0b690a69061909460a1b8a097a0b381939183a0839083a9b8a3b898b391b380b3b083
private theorem box22008_5_gram24_checked : box22008_5_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box22008_5_gram24_run (by decide +kernel)

private def box22008_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram23_right.bind (run row22008Orientation.signs 19 0x91a4a194a16461b094a0b690a690946091b7a097a0839083a9b898b391b3a0b380b370b3b083))).map Grid.toRows)
private def box22008_5_gram25_run0 : Option (Grid 12) := box22008_5_gram25_run0Rows.map Grid.ofRows
private theorem box22008_5_gram25_run0_eq : (box22008_5_gram23_right.bind (run row22008Orientation.signs 19 0x91a4a194a16461b094a0b690a690946091b7a097a0839083a9b898b391b3a0b380b370b3b083)) = box22008_5_gram25_run0 := by decide +kernel

private theorem box22008_5_gram25_run : box22008_5_gram23_right.bind (run row22008Orientation.signs 19 0x91a4a194a16461b094a0b690a690946091b7a097a0839083a9b898b391b3a0b380b370b3b083) = box22008_5_gram25_run0 :=
  box22008_5_gram25_run0_eq

def box22008_5_gram25 : Tree 12 := .close 19 0x91a4a194a16461b094a0b690a690946091b7a097a0839083a9b898b391b3a0b380b370b3b083
private theorem box22008_5_gram25_checked : box22008_5_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram25_run (by decide +kernel)

def box22008_5_gram23 : Tree 12 := .split 2 0xa1b8b051 3 11 (-122119042857205) box22008_5_gram24 box22008_5_gram25
private theorem box22008_5_gram23_checked : box22008_5_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram23_run box22008_5_gram23_left_eq box22008_5_gram23_right_eq box22008_5_gram24_checked box22008_5_gram25_checked

private def box22008_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram22_right.bind (run row22008Orientation.signs 21 0xb2a1b251a241a1b8a1b781b7b175217521a4a273a253a5b175b173b1b781a7b8a1b871b881b771b5b781))).map Grid.toRows)
private def box22008_5_gram26_run0 : Option (Grid 12) := box22008_5_gram26_run0Rows.map Grid.ofRows
private theorem box22008_5_gram26_run0_eq : (box22008_5_gram22_right.bind (run row22008Orientation.signs 21 0xb2a1b251a241a1b8a1b781b7b175217521a4a273a253a5b175b173b1b781a7b8a1b871b881b771b5b781)) = box22008_5_gram26_run0 := by decide +kernel

private theorem box22008_5_gram26_run : box22008_5_gram22_right.bind (run row22008Orientation.signs 21 0xb2a1b251a241a1b8a1b781b7b175217521a4a273a253a5b175b173b1b781a7b8a1b871b881b771b5b781) = box22008_5_gram26_run0 :=
  box22008_5_gram26_run0_eq

def box22008_5_gram26 : Tree 12 := .close 21 0xb2a1b251a241a1b8a1b781b7b175217521a4a273a253a5b175b173b1b781a7b8a1b871b881b771b5b781
private theorem box22008_5_gram26_checked : box22008_5_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram26_run (by decide +kernel)

def box22008_5_gram22 : Tree 12 := .split 2 0xa273a3b8 1 11 (90489481780540) box22008_5_gram23 box22008_5_gram26
private theorem box22008_5_gram22_checked : box22008_5_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram22_run box22008_5_gram22_left_eq box22008_5_gram22_right_eq box22008_5_gram23_checked box22008_5_gram26_checked

private def box22008_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram21_right.bind (run row22008Orientation.signs 1 0x73b5))).map Grid.toRows)
private def box22008_5_gram27_run0 : Option (Grid 12) := box22008_5_gram27_run0Rows.map Grid.ofRows
private theorem box22008_5_gram27_run0_eq : (box22008_5_gram21_right.bind (run row22008Orientation.signs 1 0x73b5)) = box22008_5_gram27_run0 := by decide +kernel

private theorem box22008_5_gram27_run : box22008_5_gram21_right.bind (run row22008Orientation.signs 1 0x73b5) = box22008_5_gram27_run0 :=
  box22008_5_gram27_run0_eq

def box22008_5_gram27 : Tree 12 := .close 1 0x73b5
private theorem box22008_5_gram27_checked : box22008_5_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram27_run (by decide +kernel)

def box22008_5_gram21 : Tree 12 := .split 4 0xa587a7b371b871b5 3 11 (-106162234018451) box22008_5_gram22 box22008_5_gram27
private theorem box22008_5_gram21_checked : box22008_5_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram21_run box22008_5_gram21_left_eq box22008_5_gram21_right_eq box22008_5_gram22_checked box22008_5_gram27_checked

def box22008_5_gram13 : Tree 12 := .split 1 0x73b8 1 11 (67375188344620) box22008_5_gram14 box22008_5_gram21
private theorem box22008_5_gram13_checked : box22008_5_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_5_gram13_run box22008_5_gram13_left_eq box22008_5_gram13_right_eq box22008_5_gram14_checked box22008_5_gram21_checked

def box22008_5_gram1 : Tree 12 := .split 16 0x21303210a5872153213071203210215321303210215321303210215321303210 3 11 (-138075851695959) box22008_5_gram2 box22008_5_gram13
private theorem box22008_5_gram1_checked : box22008_5_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_5_gram1_run box22008_5_gram1_left_eq box22008_5_gram1_right_eq box22008_5_gram2_checked box22008_5_gram13_checked

private def box22008_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_5_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120))).map Grid.toRows)
private def box22008_5_gram28_run0 : Option (Grid 12) := box22008_5_gram28_run0Rows.map Grid.ofRows
private theorem box22008_5_gram28_run0_eq : (box22008_5_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120)) = box22008_5_gram28_run0 := by decide +kernel

private theorem box22008_5_gram28_run : box22008_5_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120) = box22008_5_gram28_run0 :=
  box22008_5_gram28_run0_eq

def box22008_5_gram28 : Tree 12 := .close 5 0xb18771b5b153b3517120
private theorem box22008_5_gram28_checked : box22008_5_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_5_gram28_run (by decide +kernel)

def box22008_5_gram0 : Tree 12 := .split 17 0x213032108051502121303210b375a753215321303210a59773857185709421539460 1 11 (113603775216461) box22008_5_gram1 box22008_5_gram28
private theorem box22008_5_gram0_checked : box22008_5_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_5_start = true :=
  Tree.checkToFrom_split_eq box22008_5_gram0_run box22008_5_gram0_left_eq box22008_5_gram0_right_eq box22008_5_gram1_checked box22008_5_gram28_checked

def box22008_5 : CoherenceTree 12 := .box box22008_5_gram0

theorem box22008_5_checked : box22008_5.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22008_5_gram0)
    box22008_5_start_eq box22008_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

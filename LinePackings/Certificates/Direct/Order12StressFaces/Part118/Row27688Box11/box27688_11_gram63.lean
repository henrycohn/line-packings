module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

/-! # Gram checks for row 27688 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram17_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_11_gram63_run0 : Option (Grid 12) := box27688_11_gram63_run0Rows.map Grid.ofRows
private theorem box27688_11_gram63_run0_eq : (box27688_11_gram17_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_11_gram63_run0 := by decide +kernel

private theorem box27688_11_gram63_run : box27688_11_gram17_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_11_gram63_run0 :=
  box27688_11_gram63_run0_eq

private def box27688_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram63_run0 0 0 3 7 (63506969555342) false).map Grid.toRows)
private def box27688_11_gram63_left : Option (Grid 12) := box27688_11_gram63_leftRows.map Grid.ofRows
private theorem box27688_11_gram63_left_eq : splitChild? row27688Orientation.signs box27688_11_gram63_run0 0 0 3 7 (63506969555342) false = box27688_11_gram63_left := by decide +kernel

private def box27688_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram63_run0 0 0 3 7 (63506969555342) true).map Grid.toRows)
private def box27688_11_gram63_right : Option (Grid 12) := box27688_11_gram63_rightRows.map Grid.ofRows
private theorem box27688_11_gram63_right_eq : splitChild? row27688Orientation.signs box27688_11_gram63_run0 0 0 3 7 (63506969555342) true = box27688_11_gram63_right := by decide +kernel

private theorem box27688_11_gram64_run : box27688_11_gram63_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram63_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram63_left

private def box27688_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram63_left 0 0 1 7 (-47885108687235) false).map Grid.toRows)
private def box27688_11_gram64_left : Option (Grid 12) := box27688_11_gram64_leftRows.map Grid.ofRows
private theorem box27688_11_gram64_left_eq : splitChild? row27688Orientation.signs box27688_11_gram63_left 0 0 1 7 (-47885108687235) false = box27688_11_gram64_left := by decide +kernel

private def box27688_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram63_left 0 0 1 7 (-47885108687235) true).map Grid.toRows)
private def box27688_11_gram64_right : Option (Grid 12) := box27688_11_gram64_rightRows.map Grid.ofRows
private theorem box27688_11_gram64_right_eq : splitChild? row27688Orientation.signs box27688_11_gram63_left 0 0 1 7 (-47885108687235) true = box27688_11_gram64_right := by decide +kernel

private theorem box27688_11_gram65_run : box27688_11_gram64_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram64_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram64_left

private def box27688_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram64_left 0 0 3 7 (44501469980220) false).map Grid.toRows)
private def box27688_11_gram65_left : Option (Grid 12) := box27688_11_gram65_leftRows.map Grid.ofRows
private theorem box27688_11_gram65_left_eq : splitChild? row27688Orientation.signs box27688_11_gram64_left 0 0 3 7 (44501469980220) false = box27688_11_gram65_left := by decide +kernel

private def box27688_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram64_left 0 0 3 7 (44501469980220) true).map Grid.toRows)
private def box27688_11_gram65_right : Option (Grid 12) := box27688_11_gram65_rightRows.map Grid.ofRows
private theorem box27688_11_gram65_right_eq : splitChild? row27688Orientation.signs box27688_11_gram64_left 0 0 3 7 (44501469980220) true = box27688_11_gram65_right := by decide +kernel

private def box27688_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram65_left.bind (run row27688Orientation.signs 8 0x43a7b1a5a4713270a387a18781737031))).map Grid.toRows)
private def box27688_11_gram66_run0 : Option (Grid 12) := box27688_11_gram66_run0Rows.map Grid.ofRows
private theorem box27688_11_gram66_run0_eq : (box27688_11_gram65_left.bind (run row27688Orientation.signs 8 0x43a7b1a5a4713270a387a18781737031)) = box27688_11_gram66_run0 := by decide +kernel

private theorem box27688_11_gram66_run : box27688_11_gram65_left.bind (run row27688Orientation.signs 8 0x43a7b1a5a4713270a387a18781737031) = box27688_11_gram66_run0 :=
  box27688_11_gram66_run0_eq

private def box27688_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram66_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27688_11_gram66_left : Option (Grid 12) := box27688_11_gram66_leftRows.map Grid.ofRows
private theorem box27688_11_gram66_left_eq : splitChild? row27688Orientation.signs box27688_11_gram66_run0 0 0 1 7 (-59079677828304) false = box27688_11_gram66_left := by decide +kernel

private def box27688_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram66_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27688_11_gram66_right : Option (Grid 12) := box27688_11_gram66_rightRows.map Grid.ofRows
private theorem box27688_11_gram66_right_eq : splitChild? row27688Orientation.signs box27688_11_gram66_run0 0 0 1 7 (-59079677828304) true = box27688_11_gram66_right := by decide +kernel

private def box27688_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram66_left.bind (run row27688Orientation.signs 14 0xa940a47153714031b1a7b0a7a187a087b175b5738173807375814371))).map Grid.toRows)
private def box27688_11_gram67_run0 : Option (Grid 12) := box27688_11_gram67_run0Rows.map Grid.ofRows
private theorem box27688_11_gram67_run0_eq : (box27688_11_gram66_left.bind (run row27688Orientation.signs 14 0xa940a47153714031b1a7b0a7a187a087b175b5738173807375814371)) = box27688_11_gram67_run0 := by decide +kernel

private theorem box27688_11_gram67_run : box27688_11_gram66_left.bind (run row27688Orientation.signs 14 0xa940a47153714031b1a7b0a7a187a087b175b5738173807375814371) = box27688_11_gram67_run0 :=
  box27688_11_gram67_run0_eq

private def box27688_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram67_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram67_left : Option (Grid 12) := box27688_11_gram67_leftRows.map Grid.ofRows
private theorem box27688_11_gram67_left_eq : splitChild? row27688Orientation.signs box27688_11_gram67_run0 0 0 3 7 (34998720192659) false = box27688_11_gram67_left := by decide +kernel

private def box27688_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram67_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram67_right : Option (Grid 12) := box27688_11_gram67_rightRows.map Grid.ofRows
private theorem box27688_11_gram67_right_eq : splitChild? row27688Orientation.signs box27688_11_gram67_run0 0 0 3 7 (34998720192659) true = box27688_11_gram67_right := by decide +kernel

private def box27688_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram67_left.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490a9403210b1a590a3b173a1732173b073a0738671a471b371403182703270a940a387a187a087b1a5b493b573b173a173817380739143b371a371537143717031))).map Grid.toRows)
private def box27688_11_gram68_run0 : Option (Grid 12) := box27688_11_gram68_run0Rows.map Grid.ofRows
private theorem box27688_11_gram68_run0_eq : (box27688_11_gram67_left.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490a9403210b1a590a3b173a1732173b073a0738671a471b371403182703270a940a387a187a087b1a5b493b573b173a173817380739143b371a371537143717031)) = box27688_11_gram68_run0 := by decide +kernel

private def box27688_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_run0.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490))).map Grid.toRows)
private def box27688_11_gram68_run32 : Option (Grid 12) := box27688_11_gram68_run32Rows.map Grid.ofRows
private theorem box27688_11_gram68_run32_eq : (box27688_11_gram68_run0.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490)) = box27688_11_gram68_run32 := by decide +kernel

private def box27688_11_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_run32.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b394))).map Grid.toRows)
private def box27688_11_gram68_run64 : Option (Grid 12) := box27688_11_gram68_run64Rows.map Grid.ofRows
private theorem box27688_11_gram68_run64_eq : (box27688_11_gram68_run32.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b394)) = box27688_11_gram68_run64 := by decide +kernel

private def box27688_11_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_run64.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b371))).map Grid.toRows)
private def box27688_11_gram68_run96 : Option (Grid 12) := box27688_11_gram68_run96Rows.map Grid.ofRows
private theorem box27688_11_gram68_run96_eq : (box27688_11_gram68_run64.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b371)) = box27688_11_gram68_run96 := by decide +kernel

private def box27688_11_gram68_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_run96.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b3715371))).map Grid.toRows)
private def box27688_11_gram68_run128 : Option (Grid 12) := box27688_11_gram68_run128Rows.map Grid.ofRows
private theorem box27688_11_gram68_run128_eq : (box27688_11_gram68_run96.bind (run row27688Orientation.signs 32 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b3715371)) = box27688_11_gram68_run128 := by decide +kernel

private def box27688_11_gram68_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_run128.bind (run row27688Orientation.signs 18 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b394))).map Grid.toRows)
private def box27688_11_gram68_run160 : Option (Grid 12) := box27688_11_gram68_run160Rows.map Grid.ofRows
private theorem box27688_11_gram68_run160_eq : (box27688_11_gram68_run128.bind (run row27688Orientation.signs 18 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b394)) = box27688_11_gram68_run160 := by decide +kernel

private theorem box27688_11_gram68_run : box27688_11_gram67_left.bind (run row27688Orientation.signs 178 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490a9403210b1a590a3b173a1732173b073a0738671a471b371403182703270a940a387a187a087b1a5b493b573b173a173817380739143b371a371537143717031) = box27688_11_gram68_run160 :=
  run_from_eq row27688Orientation.signs 32 146 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490a9403210b1a590a3b173a1732173b073a0738671a471b371403182703270a940a387a187a087b1a5b493b573b173a173817380739143b371a371537143717031 box27688_11_gram68_run0_eq (run_from_eq row27688Orientation.signs 32 114 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490 box27688_11_gram68_run32_eq (run_from_eq row27688Orientation.signs 32 82 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b394 box27688_11_gram68_run64_eq (run_from_eq row27688Orientation.signs 32 50 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b371 box27688_11_gram68_run96_eq (run_from_eq row27688Orientation.signs 32 18 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b3715371 box27688_11_gram68_run128_eq (box27688_11_gram68_run160_eq)))))

private def box27688_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram68_run160 0 0 1 7 (-64676962398838) false).map Grid.toRows)
private def box27688_11_gram68_left : Option (Grid 12) := box27688_11_gram68_leftRows.map Grid.ofRows
private theorem box27688_11_gram68_left_eq : splitChild? row27688Orientation.signs box27688_11_gram68_run160 0 0 1 7 (-64676962398838) false = box27688_11_gram68_left := by decide +kernel

private def box27688_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram68_run160 0 0 1 7 (-64676962398838) true).map Grid.toRows)
private def box27688_11_gram68_right : Option (Grid 12) := box27688_11_gram68_rightRows.map Grid.ofRows
private theorem box27688_11_gram68_right_eq : splitChild? row27688Orientation.signs box27688_11_gram68_run160 0 0 1 7 (-64676962398838) true = box27688_11_gram68_right := by decide +kernel

private def box27688_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_left.bind (run row27688Orientation.signs 17 0x21b6b17661a5a673b273b17361737632327063b9b39496a3a653a371537143717031))).map Grid.toRows)
private def box27688_11_gram69_run0 : Option (Grid 12) := box27688_11_gram69_run0Rows.map Grid.ofRows
private theorem box27688_11_gram69_run0_eq : (box27688_11_gram68_left.bind (run row27688Orientation.signs 17 0x21b6b17661a5a673b273b17361737632327063b9b39496a3a653a371537143717031)) = box27688_11_gram69_run0 := by decide +kernel

private theorem box27688_11_gram69_run : box27688_11_gram68_left.bind (run row27688Orientation.signs 17 0x21b6b17661a5a673b273b17361737632327063b9b39496a3a653a371537143717031) = box27688_11_gram69_run0 :=
  box27688_11_gram69_run0_eq

def box27688_11_gram69 : Tree 12 := .close 17 0x21b6b17661a5a673b273b17361737632327063b9b39496a3a653a371537143717031
private theorem box27688_11_gram69_checked : box27688_11_gram69.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram69_run (by decide +kernel)

private def box27688_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram68_right.bind (run row27688Orientation.signs 20 0x716575a361737632a3715371327063b9a187b39496a375a3a65363527532a371537143717031b490))).map Grid.toRows)
private def box27688_11_gram70_run0 : Option (Grid 12) := box27688_11_gram70_run0Rows.map Grid.ofRows
private theorem box27688_11_gram70_run0_eq : (box27688_11_gram68_right.bind (run row27688Orientation.signs 20 0x716575a361737632a3715371327063b9a187b39496a375a3a65363527532a371537143717031b490)) = box27688_11_gram70_run0 := by decide +kernel

private theorem box27688_11_gram70_run : box27688_11_gram68_right.bind (run row27688Orientation.signs 20 0x716575a361737632a3715371327063b9a187b39496a375a3a65363527532a371537143717031b490) = box27688_11_gram70_run0 :=
  box27688_11_gram70_run0_eq

def box27688_11_gram70 : Tree 12 := .close 20 0x716575a361737632a3715371327063b9a187b39496a375a3a65363527532a371537143717031b490
private theorem box27688_11_gram70_checked : box27688_11_gram70.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram70_run (by decide +kernel)

def box27688_11_gram68 : Tree 12 := .split 178 0x63b952b6b39475a3b2735273b07375329671b571b3715371b490321052b6618597b4b39475a38673b2735273b1732173b073635276327532b571b37153718621b490321063b952b66185b39475a3b27382735273b1732173b07375329671b571b37153718621b490321052b6618597b4b394b2735273b1732173b07376b27532b571b37153718621b490321052b66185b265b39490a3b273b1732173b0737532b571b37197318621b490a9409140321052b66185b394b573b273b1732173b073b3718621b490321061a5b3945273b1732173b073a65386536352b371b490321052b6b39490a3b573b27382735273b1732173b0736372b371b490a9403210b39490a3b1732173b073b3715371b490a9403210b39490a3b1732173b07375a1a471b371b490a9403210b1a590a3b173a1732173b073a0738671a471b371403182703270a940a387a187a087b1a5b493b573b173a173817380739143b371a371537143717031 1 7 (-64676962398838) box27688_11_gram69 box27688_11_gram70
private theorem box27688_11_gram68_checked : box27688_11_gram68.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram68_run box27688_11_gram68_left_eq box27688_11_gram68_right_eq box27688_11_gram69_checked box27688_11_gram70_checked

private def box27688_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram67_right.bind (run row27688Orientation.signs 32 0x217575a35273217371535372a3527532537152b675a3b573b273527375325371b3a952b6b37575a352a3b573b273a273b3713270a940b3a9a387a08780737031))).map Grid.toRows)
private def box27688_11_gram71_run0 : Option (Grid 12) := box27688_11_gram71_run0Rows.map Grid.ofRows
private theorem box27688_11_gram71_run0_eq : (box27688_11_gram67_right.bind (run row27688Orientation.signs 32 0x217575a35273217371535372a3527532537152b675a3b573b273527375325371b3a952b6b37575a352a3b573b273a273b3713270a940b3a9a387a08780737031)) = box27688_11_gram71_run0 := by decide +kernel

private theorem box27688_11_gram71_run : box27688_11_gram67_right.bind (run row27688Orientation.signs 32 0x217575a35273217371535372a3527532537152b675a3b573b273527375325371b3a952b6b37575a352a3b573b273a273b3713270a940b3a9a387a08780737031) = box27688_11_gram71_run0 :=
  box27688_11_gram71_run0_eq

def box27688_11_gram71 : Tree 12 := .close 32 0x217575a35273217371535372a3527532537152b675a3b573b273527375325371b3a952b6b37575a352a3b573b273a273b3713270a940b3a9a387a08780737031
private theorem box27688_11_gram71_checked : box27688_11_gram71.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram71_run (by decide +kernel)

def box27688_11_gram67 : Tree 12 := .split 14 0xa940a47153714031b1a7b0a7a187a087b175b5738173807375814371 3 7 (34998720192659) box27688_11_gram68 box27688_11_gram71
private theorem box27688_11_gram67_checked : box27688_11_gram67.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram67_run box27688_11_gram67_left_eq box27688_11_gram67_right_eq box27688_11_gram68_checked box27688_11_gram71_checked

private def box27688_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram66_right.bind (run row27688Orientation.signs 29 0x2173213032102173213032102173a9402130321040312173b571a4715371437121303210b1a7a187a0874375b174817321738073758154717031))).map Grid.toRows)
private def box27688_11_gram72_run0 : Option (Grid 12) := box27688_11_gram72_run0Rows.map Grid.ofRows
private theorem box27688_11_gram72_run0_eq : (box27688_11_gram66_right.bind (run row27688Orientation.signs 29 0x2173213032102173213032102173a9402130321040312173b571a4715371437121303210b1a7a187a0874375b174817321738073758154717031)) = box27688_11_gram72_run0 := by decide +kernel

private theorem box27688_11_gram72_run : box27688_11_gram66_right.bind (run row27688Orientation.signs 29 0x2173213032102173213032102173a9402130321040312173b571a4715371437121303210b1a7a187a0874375b174817321738073758154717031) = box27688_11_gram72_run0 :=
  box27688_11_gram72_run0_eq

private def box27688_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram72_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram72_left : Option (Grid 12) := box27688_11_gram72_leftRows.map Grid.ofRows
private theorem box27688_11_gram72_left_eq : splitChild? row27688Orientation.signs box27688_11_gram72_run0 0 0 3 7 (34998720192659) false = box27688_11_gram72_left := by decide +kernel

private def box27688_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram72_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram72_right : Option (Grid 12) := box27688_11_gram72_rightRows.map Grid.ofRows
private theorem box27688_11_gram72_right_eq : splitChild? row27688Orientation.signs box27688_11_gram72_run0 0 0 3 7 (34998720192659) true = box27688_11_gram72_right := by decide +kernel

private def box27688_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram72_left.bind (run row27688Orientation.signs 32 0x7532537175212180321052b675a3b27382735273217375a1b571b371a371537121803210b3a9b1a7a387a187b1a575a371838273a173817321738073a37153718271703121303210))).map Grid.toRows)
private def box27688_11_gram73_run0 : Option (Grid 12) := box27688_11_gram73_run0Rows.map Grid.ofRows
private theorem box27688_11_gram73_run0_eq : (box27688_11_gram72_left.bind (run row27688Orientation.signs 32 0x7532537175212180321052b675a3b27382735273217375a1b571b371a371537121803210b3a9b1a7a387a187b1a575a371838273a173817321738073a37153718271703121303210)) = box27688_11_gram73_run0 := by decide +kernel

private def box27688_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram73_run0.bind (run row27688Orientation.signs 4 0x7532537175212180))).map Grid.toRows)
private def box27688_11_gram73_run32 : Option (Grid 12) := box27688_11_gram73_run32Rows.map Grid.ofRows
private theorem box27688_11_gram73_run32_eq : (box27688_11_gram73_run0.bind (run row27688Orientation.signs 4 0x7532537175212180)) = box27688_11_gram73_run32 := by decide +kernel

private theorem box27688_11_gram73_run : box27688_11_gram72_left.bind (run row27688Orientation.signs 36 0x7532537175212180321052b675a3b27382735273217375a1b571b371a371537121803210b3a9b1a7a387a187b1a575a371838273a173817321738073a37153718271703121303210) = box27688_11_gram73_run32 :=
  run_from_eq row27688Orientation.signs 32 4 0x7532537175212180321052b675a3b27382735273217375a1b571b371a371537121803210b3a9b1a7a387a187b1a575a371838273a173817321738073a37153718271703121303210 box27688_11_gram73_run0_eq (box27688_11_gram73_run32_eq)

def box27688_11_gram73 : Tree 12 := .close 36 0x7532537175212180321052b675a3b27382735273217375a1b571b371a371537121803210b3a9b1a7a387a187b1a575a371838273a173817321738073a37153718271703121303210
private theorem box27688_11_gram73_checked : box27688_11_gram73.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram73_run (by decide +kernel)

private def box27688_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram72_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733210b3a9a3872173b371))).map Grid.toRows)
private def box27688_11_gram74_run0 : Option (Grid 12) := box27688_11_gram74_run0Rows.map Grid.ofRows
private theorem box27688_11_gram74_run0_eq : (box27688_11_gram72_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733210b3a9a3872173b371)) = box27688_11_gram74_run0 := by decide +kernel

private theorem box27688_11_gram74_run : box27688_11_gram72_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733210b3a9a3872173b371) = box27688_11_gram74_run0 :=
  box27688_11_gram74_run0_eq

def box27688_11_gram74 : Tree 12 := .close 10 0x52b652a3b573b273a2733210b3a9a3872173b371
private theorem box27688_11_gram74_checked : box27688_11_gram74.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram74_run (by decide +kernel)

def box27688_11_gram72 : Tree 12 := .split 29 0x2173213032102173213032102173a9402130321040312173b571a4715371437121303210b1a7a187a0874375b174817321738073758154717031 3 7 (34998720192659) box27688_11_gram73 box27688_11_gram74
private theorem box27688_11_gram72_checked : box27688_11_gram72.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram72_run box27688_11_gram72_left_eq box27688_11_gram72_right_eq box27688_11_gram73_checked box27688_11_gram74_checked

def box27688_11_gram66 : Tree 12 := .split 8 0x43a7b1a5a4713270a387a18781737031 1 7 (-59079677828304) box27688_11_gram67 box27688_11_gram72
private theorem box27688_11_gram66_checked : box27688_11_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram66_run box27688_11_gram66_left_eq box27688_11_gram66_right_eq box27688_11_gram67_checked box27688_11_gram72_checked

private def box27688_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram65_right.bind (run row27688Orientation.signs 8 0x403143a775a3a471a173a387a0877031))).map Grid.toRows)
private def box27688_11_gram75_run0 : Option (Grid 12) := box27688_11_gram75_run0Rows.map Grid.ofRows
private theorem box27688_11_gram75_run0_eq : (box27688_11_gram65_right.bind (run row27688Orientation.signs 8 0x403143a775a3a471a173a387a0877031)) = box27688_11_gram75_run0 := by decide +kernel

private theorem box27688_11_gram75_run : box27688_11_gram65_right.bind (run row27688Orientation.signs 8 0x403143a775a3a471a173a387a0877031) = box27688_11_gram75_run0 :=
  box27688_11_gram75_run0_eq

private def box27688_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram75_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27688_11_gram75_left : Option (Grid 12) := box27688_11_gram75_leftRows.map Grid.ofRows
private theorem box27688_11_gram75_left_eq : splitChild? row27688Orientation.signs box27688_11_gram75_run0 0 0 1 7 (-59079677828304) false = box27688_11_gram75_left := by decide +kernel

private def box27688_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram75_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27688_11_gram75_right : Option (Grid 12) := box27688_11_gram75_rightRows.map Grid.ofRows
private theorem box27688_11_gram75_right_eq : splitChild? row27688Orientation.signs box27688_11_gram75_run0 0 0 1 7 (-59079677828304) true = box27688_11_gram75_right := by decide +kernel

private def box27688_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram75_left.bind (run row27688Orientation.signs 2 0xa940a073))).map Grid.toRows)
private def box27688_11_gram76_run0 : Option (Grid 12) := box27688_11_gram76_run0Rows.map Grid.ofRows
private theorem box27688_11_gram76_run0_eq : (box27688_11_gram75_left.bind (run row27688Orientation.signs 2 0xa940a073)) = box27688_11_gram76_run0 := by decide +kernel

private theorem box27688_11_gram76_run : box27688_11_gram75_left.bind (run row27688Orientation.signs 2 0xa940a073) = box27688_11_gram76_run0 :=
  box27688_11_gram76_run0_eq

private def box27688_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram76_run0 0 0 3 7 (54004219767781) false).map Grid.toRows)
private def box27688_11_gram76_left : Option (Grid 12) := box27688_11_gram76_leftRows.map Grid.ofRows
private theorem box27688_11_gram76_left_eq : splitChild? row27688Orientation.signs box27688_11_gram76_run0 0 0 3 7 (54004219767781) false = box27688_11_gram76_left := by decide +kernel

private def box27688_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram76_run0 0 0 3 7 (54004219767781) true).map Grid.toRows)
private def box27688_11_gram76_right : Option (Grid 12) := box27688_11_gram76_rightRows.map Grid.ofRows
private theorem box27688_11_gram76_right_eq : splitChild? row27688Orientation.signs box27688_11_gram76_run0 0 0 3 7 (54004219767781) true = box27688_11_gram76_right := by decide +kernel

private def box27688_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram76_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a353717031))).map Grid.toRows)
private def box27688_11_gram77_run0 : Option (Grid 12) := box27688_11_gram77_run0Rows.map Grid.ofRows
private theorem box27688_11_gram77_run0_eq : (box27688_11_gram76_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a353717031)) = box27688_11_gram77_run0 := by decide +kernel

private theorem box27688_11_gram77_run : box27688_11_gram76_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a353717031) = box27688_11_gram77_run0 :=
  box27688_11_gram77_run0_eq

def box27688_11_gram77 : Tree 12 := .close 11 0x52b6b573b27352733270b3a9a387b37575a353717031
private theorem box27688_11_gram77_checked : box27688_11_gram77.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram77_run (by decide +kernel)

private def box27688_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram76_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031))).map Grid.toRows)
private def box27688_11_gram78_run0 : Option (Grid 12) := box27688_11_gram78_run0Rows.map Grid.ofRows
private theorem box27688_11_gram78_run0_eq : (box27688_11_gram76_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031)) = box27688_11_gram78_run0 := by decide +kernel

private theorem box27688_11_gram78_run : box27688_11_gram76_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031) = box27688_11_gram78_run0 :=
  box27688_11_gram78_run0_eq

def box27688_11_gram78 : Tree 12 := .close 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031
private theorem box27688_11_gram78_checked : box27688_11_gram78.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram78_run (by decide +kernel)

def box27688_11_gram76 : Tree 12 := .split 2 0xa940a073 3 7 (54004219767781) box27688_11_gram77 box27688_11_gram78
private theorem box27688_11_gram76_checked : box27688_11_gram76.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram76_run box27688_11_gram76_left_eq box27688_11_gram76_right_eq box27688_11_gram77_checked box27688_11_gram78_checked

private def box27688_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram75_right.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b37170513270a940b3a952b6b17575a390a3b573b273b173537170515041a940b3a9b375b175a471547140313270a940a187817575a3b573a073a471537143717031))).map Grid.toRows)
private def box27688_11_gram79_run0 : Option (Grid 12) := box27688_11_gram79_run0Rows.map Grid.ofRows
private theorem box27688_11_gram79_run0_eq : (box27688_11_gram75_right.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b37170513270a940b3a952b6b17575a390a3b573b273b173537170515041a940b3a9b375b175a471547140313270a940a187817575a3b573a073a471537143717031)) = box27688_11_gram79_run0 := by decide +kernel

private def box27688_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram79_run0.bind (run row27688Orientation.signs 24 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b371))).map Grid.toRows)
private def box27688_11_gram79_run32 : Option (Grid 12) := box27688_11_gram79_run32Rows.map Grid.ofRows
private theorem box27688_11_gram79_run32_eq : (box27688_11_gram79_run0.bind (run row27688Orientation.signs 24 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b371)) = box27688_11_gram79_run32 := by decide +kernel

private theorem box27688_11_gram79_run : box27688_11_gram75_right.bind (run row27688Orientation.signs 56 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b37170513270a940b3a952b6b17575a390a3b573b273b173537170515041a940b3a9b375b175a471547140313270a940a187817575a3b573a073a471537143717031) = box27688_11_gram79_run32 :=
  run_from_eq row27688Orientation.signs 32 24 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b37170513270a940b3a952b6b17575a390a3b573b273b173537170515041a940b3a9b375b175a471547140313270a940a187817575a3b573a073a471537143717031 box27688_11_gram79_run0_eq (box27688_11_gram79_run32_eq)

def box27688_11_gram79 : Tree 12 := .close 56 0xb562b571b27152b621a5a175b265b273a2735273b173b5627532b5713270b3a952b6b265b2735273b1732173b571b37170513270a940b3a952b6b17575a390a3b573b273b173537170515041a940b3a9b375b175a471547140313270a940a187817575a3b573a073a471537143717031
private theorem box27688_11_gram79_checked : box27688_11_gram79.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram79_run (by decide +kernel)

def box27688_11_gram75 : Tree 12 := .split 8 0x403143a775a3a471a173a387a0877031 1 7 (-59079677828304) box27688_11_gram76 box27688_11_gram79
private theorem box27688_11_gram75_checked : box27688_11_gram75.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram75_run box27688_11_gram75_left_eq box27688_11_gram75_right_eq box27688_11_gram76_checked box27688_11_gram79_checked

def box27688_11_gram65 : Tree 12 := .split 0 0x0 3 7 (44501469980220) box27688_11_gram66 box27688_11_gram75
private theorem box27688_11_gram65_checked : box27688_11_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram65_run box27688_11_gram65_left_eq box27688_11_gram65_right_eq box27688_11_gram66_checked box27688_11_gram75_checked

private def box27688_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram64_right.bind (run row27688Orientation.signs 32 0xa087217370322130321021732130321021732130321021732130321021732130321021732130321097b49174217321303210b4a72130b17597b42173a073b571b471a47153713270b1a7a187a175b174758175417031))).map Grid.toRows)
private def box27688_11_gram80_run0 : Option (Grid 12) := box27688_11_gram80_run0Rows.map Grid.ofRows
private theorem box27688_11_gram80_run0_eq : (box27688_11_gram64_right.bind (run row27688Orientation.signs 32 0xa087217370322130321021732130321021732130321021732130321021732130321021732130321097b49174217321303210b4a72130b17597b42173a073b571b471a47153713270b1a7a187a175b174758175417031)) = box27688_11_gram80_run0 := by decide +kernel

private def box27688_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram80_run0.bind (run row27688Orientation.signs 11 0xa0872173703221303210217321303210217321303210))).map Grid.toRows)
private def box27688_11_gram80_run32 : Option (Grid 12) := box27688_11_gram80_run32Rows.map Grid.ofRows
private theorem box27688_11_gram80_run32_eq : (box27688_11_gram80_run0.bind (run row27688Orientation.signs 11 0xa0872173703221303210217321303210217321303210)) = box27688_11_gram80_run32 := by decide +kernel

private theorem box27688_11_gram80_run : box27688_11_gram64_right.bind (run row27688Orientation.signs 43 0xa087217370322130321021732130321021732130321021732130321021732130321021732130321097b49174217321303210b4a72130b17597b42173a073b571b471a47153713270b1a7a187a175b174758175417031) = box27688_11_gram80_run32 :=
  run_from_eq row27688Orientation.signs 32 11 0xa087217370322130321021732130321021732130321021732130321021732130321021732130321097b49174217321303210b4a72130b17597b42173a073b571b471a47153713270b1a7a187a175b174758175417031 box27688_11_gram80_run0_eq (box27688_11_gram80_run32_eq)

private def box27688_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram80_run32 0 0 3 7 (44501469980220) false).map Grid.toRows)
private def box27688_11_gram80_left : Option (Grid 12) := box27688_11_gram80_leftRows.map Grid.ofRows
private theorem box27688_11_gram80_left_eq : splitChild? row27688Orientation.signs box27688_11_gram80_run32 0 0 3 7 (44501469980220) false = box27688_11_gram80_left := by decide +kernel

private def box27688_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram80_run32 0 0 3 7 (44501469980220) true).map Grid.toRows)
private def box27688_11_gram80_right : Option (Grid 12) := box27688_11_gram80_rightRows.map Grid.ofRows
private theorem box27688_11_gram80_right_eq : splitChild? row27688Orientation.signs box27688_11_gram80_run32 0 0 3 7 (44501469980220) true = box27688_11_gram80_right := by decide +kernel

private def box27688_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram80_left.bind (run row27688Orientation.signs 32 0x753275815371321085a752b6b2732173753221303210b3a952b6a974b27352732173b571a471b371a3715371973121303210b1a7a187719491738173217321303210))).map Grid.toRows)
private def box27688_11_gram81_run0 : Option (Grid 12) := box27688_11_gram81_run0Rows.map Grid.ofRows
private theorem box27688_11_gram81_run0_eq : (box27688_11_gram80_left.bind (run row27688Orientation.signs 32 0x753275815371321085a752b6b2732173753221303210b3a952b6a974b27352732173b571a471b371a3715371973121303210b1a7a187719491738173217321303210)) = box27688_11_gram81_run0 := by decide +kernel

private def box27688_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram81_run0.bind (run row27688Orientation.signs 1 0x7532))).map Grid.toRows)
private def box27688_11_gram81_run32 : Option (Grid 12) := box27688_11_gram81_run32Rows.map Grid.ofRows
private theorem box27688_11_gram81_run32_eq : (box27688_11_gram81_run0.bind (run row27688Orientation.signs 1 0x7532)) = box27688_11_gram81_run32 := by decide +kernel

private theorem box27688_11_gram81_run : box27688_11_gram80_left.bind (run row27688Orientation.signs 33 0x753275815371321085a752b6b2732173753221303210b3a952b6a974b27352732173b571a471b371a3715371973121303210b1a7a187719491738173217321303210) = box27688_11_gram81_run32 :=
  run_from_eq row27688Orientation.signs 32 1 0x753275815371321085a752b6b2732173753221303210b3a952b6a974b27352732173b571a471b371a3715371973121303210b1a7a187719491738173217321303210 box27688_11_gram81_run0_eq (box27688_11_gram81_run32_eq)

def box27688_11_gram81 : Tree 12 := .close 33 0x753275815371321085a752b6b2732173753221303210b3a952b6a974b27352732173b571a471b371a3715371973121303210b1a7a187719491738173217321303210
private theorem box27688_11_gram81_checked : box27688_11_gram81.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram81_run (by decide +kernel)

private def box27688_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram80_right.bind (run row27688Orientation.signs 10 0x52b6b573b27352733210b3a9a3872173b371a940))).map Grid.toRows)
private def box27688_11_gram82_run0 : Option (Grid 12) := box27688_11_gram82_run0Rows.map Grid.ofRows
private theorem box27688_11_gram82_run0_eq : (box27688_11_gram80_right.bind (run row27688Orientation.signs 10 0x52b6b573b27352733210b3a9a3872173b371a940)) = box27688_11_gram82_run0 := by decide +kernel

private theorem box27688_11_gram82_run : box27688_11_gram80_right.bind (run row27688Orientation.signs 10 0x52b6b573b27352733210b3a9a3872173b371a940) = box27688_11_gram82_run0 :=
  box27688_11_gram82_run0_eq

def box27688_11_gram82 : Tree 12 := .close 10 0x52b6b573b27352733210b3a9a3872173b371a940
private theorem box27688_11_gram82_checked : box27688_11_gram82.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram82_run (by decide +kernel)

def box27688_11_gram80 : Tree 12 := .split 43 0xa087217370322130321021732130321021732130321021732130321021732130321021732130321097b49174217321303210b4a72130b17597b42173a073b571b471a47153713270b1a7a187a175b174758175417031 3 7 (44501469980220) box27688_11_gram81 box27688_11_gram82
private theorem box27688_11_gram80_checked : box27688_11_gram80.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram80_run box27688_11_gram80_left_eq box27688_11_gram80_right_eq box27688_11_gram81_checked box27688_11_gram82_checked

def box27688_11_gram64 : Tree 12 := .split 0 0x0 1 7 (-47885108687235) box27688_11_gram65 box27688_11_gram80
private theorem box27688_11_gram64_checked : box27688_11_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram64_run box27688_11_gram64_left_eq box27688_11_gram64_right_eq box27688_11_gram65_checked box27688_11_gram80_checked

private def box27688_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram63_right.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3b5a375a38573527370313270b3a7a387538752b6b3a57385b5a375a3b5738573a173705170315031b3a7a387538773857583857350435387738575a343a7a387))).map Grid.toRows)
private def box27688_11_gram83_run0 : Option (Grid 12) := box27688_11_gram83_run0Rows.map Grid.ofRows
private theorem box27688_11_gram83_run0_eq : (box27688_11_gram63_right.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3b5a375a38573527370313270b3a7a387538752b6b3a57385b5a375a3b5738573a173705170315031b3a7a387538773857583857350435387738575a343a7a387)) = box27688_11_gram83_run0 := by decide +kernel

private def box27688_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram83_run0.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3))).map Grid.toRows)
private def box27688_11_gram83_run32 : Option (Grid 12) := box27688_11_gram83_run32Rows.map Grid.ofRows
private theorem box27688_11_gram83_run32_eq : (box27688_11_gram83_run0.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3)) = box27688_11_gram83_run32 := by decide +kernel

private def box27688_11_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram83_run32.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7))).map Grid.toRows)
private def box27688_11_gram83_run64 : Option (Grid 12) := box27688_11_gram83_run64Rows.map Grid.ofRows
private theorem box27688_11_gram83_run64_eq : (box27688_11_gram83_run32.bind (run row27688Orientation.signs 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7)) = box27688_11_gram83_run64 := by decide +kernel

private theorem box27688_11_gram83_run : box27688_11_gram63_right.bind (run row27688Orientation.signs 96 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3b5a375a38573527370313270b3a7a387538752b6b3a57385b5a375a3b5738573a173705170315031b3a7a387538773857583857350435387738575a343a7a387) = box27688_11_gram83_run64 :=
  run_from_eq row27688Orientation.signs 32 64 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3b5a375a38573527370313270b3a7a387538752b6b3a57385b5a375a3b5738573a173705170315031b3a7a387538773857583857350435387738575a343a7a387 box27688_11_gram83_run0_eq (run_from_eq row27688Orientation.signs 32 32 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3 box27688_11_gram83_run32_eq (box27688_11_gram83_run64_eq))

def box27688_11_gram83 : Tree 12 := .close 96 0x763076206073706376b2637260727062703163b996a360a3a653765363b9b7a396a363b9a6b5b3a57385637596a3b5a376b2635263716351a051327063b996b7b3a7a387538752b6a6b5b3a573856175b265b7a3b5a375a3a97385735273a15376b2615270517031503132702150b3a7a387538752b6b3a57385a175b265b7a3b5a375a38573527370313270b3a7a387538752b6b3a57385b5a375a3b5738573a173705170315031b3a7a387538773857583857350435387738575a343a7a387
private theorem box27688_11_gram83_checked : box27688_11_gram83.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram83_run (by decide +kernel)

def box27688_11_gram63 : Tree 12 := .split 1 0x7541 3 7 (63506969555342) box27688_11_gram64 box27688_11_gram83
theorem box27688_11_gram63_checked : box27688_11_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram63_run box27688_11_gram63_left_eq box27688_11_gram63_right_eq box27688_11_gram64_checked box27688_11_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

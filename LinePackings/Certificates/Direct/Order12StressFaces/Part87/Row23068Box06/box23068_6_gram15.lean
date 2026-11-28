module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

/-! # Gram checks for row 23068 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram3_right.bind (run row23068Orientation.signs 1 0x8073))).map Grid.toRows)
private def box23068_6_gram15_run0 : Option (Grid 12) := box23068_6_gram15_run0Rows.map Grid.ofRows
private theorem box23068_6_gram15_run0_eq : (box23068_6_gram3_right.bind (run row23068Orientation.signs 1 0x8073)) = box23068_6_gram15_run0 := by decide +kernel

private theorem box23068_6_gram15_run : box23068_6_gram3_right.bind (run row23068Orientation.signs 1 0x8073) = box23068_6_gram15_run0 :=
  box23068_6_gram15_run0_eq

private def box23068_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram15_run0 0 0 0 5 (184853645898218) false).map Grid.toRows)
private def box23068_6_gram15_left : Option (Grid 12) := box23068_6_gram15_leftRows.map Grid.ofRows
private theorem box23068_6_gram15_left_eq : splitChild? row23068Orientation.signs box23068_6_gram15_run0 0 0 0 5 (184853645898218) false = box23068_6_gram15_left := by decide +kernel

private def box23068_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram15_run0 0 0 0 5 (184853645898218) true).map Grid.toRows)
private def box23068_6_gram15_right : Option (Grid 12) := box23068_6_gram15_rightRows.map Grid.ofRows
private theorem box23068_6_gram15_right_eq : splitChild? row23068Orientation.signs box23068_6_gram15_run0 0 0 0 5 (184853645898218) true = box23068_6_gram15_right := by decide +kernel

private def box23068_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram15_left.bind (run row23068Orientation.signs 4 0x2130321061b52150))).map Grid.toRows)
private def box23068_6_gram16_run0 : Option (Grid 12) := box23068_6_gram16_run0Rows.map Grid.ofRows
private theorem box23068_6_gram16_run0_eq : (box23068_6_gram15_left.bind (run row23068Orientation.signs 4 0x2130321061b52150)) = box23068_6_gram16_run0 := by decide +kernel

private theorem box23068_6_gram16_run : box23068_6_gram15_left.bind (run row23068Orientation.signs 4 0x2130321061b52150) = box23068_6_gram16_run0 :=
  box23068_6_gram16_run0_eq

private def box23068_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram16_run0 0 0 1 11 (65857378870351) false).map Grid.toRows)
private def box23068_6_gram16_left : Option (Grid 12) := box23068_6_gram16_leftRows.map Grid.ofRows
private theorem box23068_6_gram16_left_eq : splitChild? row23068Orientation.signs box23068_6_gram16_run0 0 0 1 11 (65857378870351) false = box23068_6_gram16_left := by decide +kernel

private def box23068_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram16_run0 0 0 1 11 (65857378870351) true).map Grid.toRows)
private def box23068_6_gram16_right : Option (Grid 12) := box23068_6_gram16_rightRows.map Grid.ofRows
private theorem box23068_6_gram16_right_eq : splitChild? row23068Orientation.signs box23068_6_gram16_run0 0 0 1 11 (65857378870351) true = box23068_6_gram16_right := by decide +kernel

private def box23068_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram16_left.bind (run row23068Orientation.signs 32 0x709454b140514390b460746054b14051b460b762605254b1405165b091b0b960b460764054b14051b460605254b165b0b460b310703285b1b251b05121303210))).map Grid.toRows)
private def box23068_6_gram17_run0 : Option (Grid 12) := box23068_6_gram17_run0Rows.map Grid.ofRows
private theorem box23068_6_gram17_run0_eq : (box23068_6_gram16_left.bind (run row23068Orientation.signs 32 0x709454b140514390b460746054b14051b460b762605254b1405165b091b0b960b460764054b14051b460605254b165b0b460b310703285b1b251b05121303210)) = box23068_6_gram17_run0 := by decide +kernel

private theorem box23068_6_gram17_run : box23068_6_gram16_left.bind (run row23068Orientation.signs 32 0x709454b140514390b460746054b14051b460b762605254b1405165b091b0b960b460764054b14051b460605254b165b0b460b310703285b1b251b05121303210) = box23068_6_gram17_run0 :=
  box23068_6_gram17_run0_eq

private def box23068_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram17_run0 0 0 0 5 (174093501603806) false).map Grid.toRows)
private def box23068_6_gram17_left : Option (Grid 12) := box23068_6_gram17_leftRows.map Grid.ofRows
private theorem box23068_6_gram17_left_eq : splitChild? row23068Orientation.signs box23068_6_gram17_run0 0 0 0 5 (174093501603806) false = box23068_6_gram17_left := by decide +kernel

private def box23068_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram17_run0 0 0 0 5 (174093501603806) true).map Grid.toRows)
private def box23068_6_gram17_right : Option (Grid 12) := box23068_6_gram17_rightRows.map Grid.ofRows
private theorem box23068_6_gram17_right_eq : splitChild? row23068Orientation.signs box23068_6_gram17_run0 0 0 0 5 (174093501603806) true = box23068_6_gram17_right := by decide +kernel

private def box23068_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram17_left.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b184b1ba71b751b251923165b061b0b4904390b960b46074604350764084302130321071947094a184605275327132703284b1b351b05140513250215084305310))).map Grid.toRows)
private def box23068_6_gram18_run0 : Option (Grid 12) := box23068_6_gram18_run0Rows.map Grid.ofRows
private theorem box23068_6_gram18_run0_eq : (box23068_6_gram17_left.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b184b1ba71b751b251923165b061b0b4904390b960b46074604350764084302130321071947094a184605275327132703284b1b351b05140513250215084305310)) = box23068_6_gram18_run0 := by decide +kernel

private def box23068_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram18_run0.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b1))).map Grid.toRows)
private def box23068_6_gram18_run32 : Option (Grid 12) := box23068_6_gram18_run32Rows.map Grid.ofRows
private theorem box23068_6_gram18_run32_eq : (box23068_6_gram18_run0.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b1)) = box23068_6_gram18_run32 := by decide +kernel

private def box23068_6_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram18_run32.bind (run row23068Orientation.signs 8 0x21a4a16442a3a273a24343a2a132a6b1))).map Grid.toRows)
private def box23068_6_gram18_run64 : Option (Grid 12) := box23068_6_gram18_run64Rows.map Grid.ofRows
private theorem box23068_6_gram18_run64_eq : (box23068_6_gram18_run32.bind (run row23068Orientation.signs 8 0x21a4a16442a3a273a24343a2a132a6b1)) = box23068_6_gram18_run64 := by decide +kernel

private theorem box23068_6_gram18_run : box23068_6_gram17_left.bind (run row23068Orientation.signs 72 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b184b1ba71b751b251923165b061b0b4904390b960b46074604350764084302130321071947094a184605275327132703284b1b351b05140513250215084305310) = box23068_6_gram18_run64 :=
  run_from_eq row23068Orientation.signs 32 40 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b184b1ba71b751b251923165b061b0b4904390b960b46074604350764084302130321071947094a184605275327132703284b1b351b05140513250215084305310 box23068_6_gram18_run0_eq (run_from_eq row23068Orientation.signs 32 8 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b1 box23068_6_gram18_run32_eq (box23068_6_gram18_run64_eq))

def box23068_6_gram18 : Tree 12 := .close 72 0x21a4a16442a3a273a24343a2a132a6b1ba71b7514321649021303210a3b87194a683a273427375327432ba714371b7514231432161b021303210a3b8429792b67194a18463526052b7327532713286b184b1ba71b751b251923165b061b0b4904390b960b46074604350764084302130321071947094a184605275327132703284b1b351b05140513250215084305310
private theorem box23068_6_gram18_checked : box23068_6_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram18_run (by decide +kernel)

private def box23068_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram17_right.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460764084303210429771947094a184875380536052b73275327132703284b154b180b1b351b251b0514051923165b04390b4607460325021507640953084305310))).map Grid.toRows)
private def box23068_6_gram19_run0 : Option (Grid 12) := box23068_6_gram19_run0Rows.map Grid.ofRows
private theorem box23068_6_gram19_run0_eq : (box23068_6_gram17_right.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460764084303210429771947094a184875380536052b73275327132703284b154b180b1b351b251b0514051923165b04390b4607460325021507640953084305310)) = box23068_6_gram19_run0 := by decide +kernel

private def box23068_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram19_run0.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460))).map Grid.toRows)
private def box23068_6_gram19_run32 : Option (Grid 12) := box23068_6_gram19_run32Rows.map Grid.ofRows
private theorem box23068_6_gram19_run32_eq : (box23068_6_gram19_run0.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460)) = box23068_6_gram19_run32 := by decide +kernel

private def box23068_6_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram19_run32.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba71846143514051))).map Grid.toRows)
private def box23068_6_gram19_run64 : Option (Grid 12) := box23068_6_gram19_run64Rows.map Grid.ofRows
private theorem box23068_6_gram19_run64_eq : (box23068_6_gram19_run32.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba71846143514051)) = box23068_6_gram19_run64 := by decide +kernel

private def box23068_6_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram19_run64.bind (run row23068Orientation.signs 4 0x7052753275b1b7a1))).map Grid.toRows)
private def box23068_6_gram19_run96 : Option (Grid 12) := box23068_6_gram19_run96Rows.map Grid.ofRows
private theorem box23068_6_gram19_run96_eq : (box23068_6_gram19_run64.bind (run row23068Orientation.signs 4 0x7052753275b1b7a1)) = box23068_6_gram19_run96 := by decide +kernel

private theorem box23068_6_gram19_run : box23068_6_gram17_right.bind (run row23068Orientation.signs 100 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460764084303210429771947094a184875380536052b73275327132703284b154b180b1b351b251b0514051923165b04390b4607460325021507640953084305310) = box23068_6_gram19_run96 :=
  run_from_eq row23068Orientation.signs 32 68 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460764084303210429771947094a184875380536052b73275327132703284b154b180b1b351b251b0514051923165b04390b4607460325021507640953084305310 box23068_6_gram19_run0_eq (run_from_eq row23068Orientation.signs 32 36 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460 box23068_6_gram19_run32_eq (run_from_eq row23068Orientation.signs 32 4 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba71846143514051 box23068_6_gram19_run64_eq (box23068_6_gram19_run96_eq)))

def box23068_6_gram19 : Tree 12 := .close 100 0x7052753275b1b7a1ba8153713271b751ba4170317321b460a1b881a471a4a184a132ba7184614051543161b064908430a3b8b7957194a184a27360527432b781ba718461435140519541432165b043b061b0a3b84297b7957194a18460527532713286b184b154b1b781ba71b751954195319231423165b091b061b0b49064904390b960b4607460764084303210429771947094a184875380536052b73275327132703284b154b180b1b351b251b0514051923165b04390b4607460325021507640953084305310
private theorem box23068_6_gram19_checked : box23068_6_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram19_run (by decide +kernel)

def box23068_6_gram17 : Tree 12 := .split 32 0x709454b140514390b460746054b14051b460b762605254b1405165b091b0b960b460764054b14051b460605254b165b0b460b310703285b1b251b05121303210 0 5 (174093501603806) box23068_6_gram18 box23068_6_gram19
private theorem box23068_6_gram17_checked : box23068_6_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram17_run box23068_6_gram17_left_eq box23068_6_gram17_right_eq box23068_6_gram18_checked box23068_6_gram19_checked

private def box23068_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram16_right.bind (run row23068Orientation.signs 28 0x709454b161b064904390b46074607640405154b1b46064904051b796605254b165b0b490b960b460605265b0b310703285b1b05121303210))).map Grid.toRows)
private def box23068_6_gram20_run0 : Option (Grid 12) := box23068_6_gram20_run0Rows.map Grid.ofRows
private theorem box23068_6_gram20_run0_eq : (box23068_6_gram16_right.bind (run row23068Orientation.signs 28 0x709454b161b064904390b46074607640405154b1b46064904051b796605254b165b0b490b960b460605265b0b310703285b1b05121303210)) = box23068_6_gram20_run0 := by decide +kernel

private theorem box23068_6_gram20_run : box23068_6_gram16_right.bind (run row23068Orientation.signs 28 0x709454b161b064904390b46074607640405154b1b46064904051b796605254b165b0b490b960b460605265b0b310703285b1b05121303210) = box23068_6_gram20_run0 :=
  box23068_6_gram20_run0_eq

private def box23068_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram20_run0 0 0 0 5 (174093501603806) false).map Grid.toRows)
private def box23068_6_gram20_left : Option (Grid 12) := box23068_6_gram20_leftRows.map Grid.ofRows
private theorem box23068_6_gram20_left_eq : splitChild? row23068Orientation.signs box23068_6_gram20_run0 0 0 0 5 (174093501603806) false = box23068_6_gram20_left := by decide +kernel

private def box23068_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram20_run0 0 0 0 5 (174093501603806) true).map Grid.toRows)
private def box23068_6_gram20_right : Option (Grid 12) := box23068_6_gram20_rightRows.map Grid.ofRows
private theorem box23068_6_gram20_right_eq : splitChild? row23068Orientation.signs box23068_6_gram20_run0 0 0 0 5 (174093501603806) true = box23068_6_gram20_right := by decide +kernel

private def box23068_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram20_left.bind (run row23068Orientation.signs 32 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b7519231b4904390b960b46074609260764021303210429771947094a1846052b73275327132703284b1b351b251b0514051923191b0746032502150764065105310))).map Grid.toRows)
private def box23068_6_gram21_run0 : Option (Grid 12) := box23068_6_gram21_run0Rows.map Grid.ofRows
private theorem box23068_6_gram21_run0_eq : (box23068_6_gram20_left.bind (run row23068Orientation.signs 32 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b7519231b4904390b960b46074609260764021303210429771947094a1846052b73275327132703284b1b351b251b0514051923191b0746032502150764065105310)) = box23068_6_gram21_run0 := by decide +kernel

private def box23068_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram21_run0.bind (run row23068Orientation.signs 32 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b751))).map Grid.toRows)
private def box23068_6_gram21_run32 : Option (Grid 12) := box23068_6_gram21_run32Rows.map Grid.ofRows
private theorem box23068_6_gram21_run32_eq : (box23068_6_gram21_run0.bind (run row23068Orientation.signs 32 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b751)) = box23068_6_gram21_run32 := by decide +kernel

private def box23068_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram21_run32.bind (run row23068Orientation.signs 3 0x21a442a3a273))).map Grid.toRows)
private def box23068_6_gram21_run64 : Option (Grid 12) := box23068_6_gram21_run64Rows.map Grid.ofRows
private theorem box23068_6_gram21_run64_eq : (box23068_6_gram21_run32.bind (run row23068Orientation.signs 3 0x21a442a3a273)) = box23068_6_gram21_run64 := by decide +kernel

private theorem box23068_6_gram21_run : box23068_6_gram20_left.bind (run row23068Orientation.signs 67 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b7519231b4904390b960b46074609260764021303210429771947094a1846052b73275327132703284b1b351b251b0514051923191b0746032502150764065105310) = box23068_6_gram21_run64 :=
  run_from_eq row23068Orientation.signs 32 35 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b7519231b4904390b960b46074609260764021303210429771947094a1846052b73275327132703284b1b351b251b0514051923191b0746032502150764065105310 box23068_6_gram21_run0_eq (run_from_eq row23068Orientation.signs 32 3 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b751 box23068_6_gram21_run32_eq (box23068_6_gram21_run64_eq))

def box23068_6_gram21 : Tree 12 := .close 67 0x21a442a3a273a24343a2a13242314321439021303210a3b8a2734273ba714371b751745140514321435021303210a3b8b7a84297a1b4719487537532713254b142b1ba71b7519231b4904390b960b46074609260764021303210429771947094a1846052b73275327132703284b1b351b251b0514051923191b0746032502150764065105310
private theorem box23068_6_gram21_checked : box23068_6_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram21_run (by decide +kernel)

private def box23068_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram20_right.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781ba71b7514051b490b960b4607460764032107194a18487536052b73275327132703284b154b1b351b251b051405165b091b0b460746032502150764084305310))).map Grid.toRows)
private def box23068_6_gram22_run0 : Option (Grid 12) := box23068_6_gram22_run0Rows.map Grid.ofRows
private theorem box23068_6_gram22_run0_eq : (box23068_6_gram20_right.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781ba71b7514051b490b960b4607460764032107194a18487536052b73275327132703284b154b1b351b251b051405165b091b0b460746032502150764084305310)) = box23068_6_gram22_run0 := by decide +kernel

private def box23068_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram22_run0.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781))).map Grid.toRows)
private def box23068_6_gram22_run32 : Option (Grid 12) := box23068_6_gram22_run32Rows.map Grid.ofRows
private theorem box23068_6_gram22_run32_eq : (box23068_6_gram22_run0.bind (run row23068Orientation.signs 32 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781)) = box23068_6_gram22_run32 := by decide +kernel

private def box23068_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram22_run32.bind (run row23068Orientation.signs 8 0x7052753275b1b7a1ba81ba713271b751))).map Grid.toRows)
private def box23068_6_gram22_run64 : Option (Grid 12) := box23068_6_gram22_run64Rows.map Grid.ofRows
private theorem box23068_6_gram22_run64_eq : (box23068_6_gram22_run32.bind (run row23068Orientation.signs 8 0x7052753275b1b7a1ba81ba713271b751)) = box23068_6_gram22_run64 := by decide +kernel

private theorem box23068_6_gram22_run : box23068_6_gram20_right.bind (run row23068Orientation.signs 72 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781ba71b7514051b490b960b4607460764032107194a18487536052b73275327132703284b154b1b351b251b051405165b091b0b460746032502150764084305310) = box23068_6_gram22_run64 :=
  run_from_eq row23068Orientation.signs 32 40 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781ba71b7514051b490b960b4607460764032107194a18487536052b73275327132703284b154b1b351b251b051405165b091b0b460746032502150764084305310 box23068_6_gram22_run0_eq (run_from_eq row23068Orientation.signs 32 8 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781 box23068_6_gram22_run32_eq (box23068_6_gram22_run64_eq))

def box23068_6_gram22 : Tree 12 := .close 72 0x7052753275b1b7a1ba81ba713271b75170317321b7a8a1b481a471a487a3a13284b1ba71b751b490b460a3b8b7a8a1b4719487a3a273ba71b75174514051b490a3b8a1b4719487537532713254b1b781ba71b7514051b490b960b4607460764032107194a18487536052b73275327132703284b154b1b351b251b051405165b091b0b460746032502150764084305310
private theorem box23068_6_gram22_checked : box23068_6_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram22_run (by decide +kernel)

def box23068_6_gram20 : Tree 12 := .split 28 0x709454b161b064904390b46074607640405154b1b46064904051b796605254b165b0b490b960b460605265b0b310703285b1b05121303210 0 5 (174093501603806) box23068_6_gram21 box23068_6_gram22
private theorem box23068_6_gram20_checked : box23068_6_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram20_run box23068_6_gram20_left_eq box23068_6_gram20_right_eq box23068_6_gram21_checked box23068_6_gram22_checked

def box23068_6_gram16 : Tree 12 := .split 4 0x2130321061b52150 1 11 (65857378870351) box23068_6_gram17 box23068_6_gram20
private theorem box23068_6_gram16_checked : box23068_6_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram16_run box23068_6_gram16_left_eq box23068_6_gram16_right_eq box23068_6_gram17_checked box23068_6_gram20_checked

private def box23068_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram15_right.bind (run row23068Orientation.signs 3 0x70324210b051))).map Grid.toRows)
private def box23068_6_gram23_run0 : Option (Grid 12) := box23068_6_gram23_run0Rows.map Grid.ofRows
private theorem box23068_6_gram23_run0_eq : (box23068_6_gram15_right.bind (run row23068Orientation.signs 3 0x70324210b051)) = box23068_6_gram23_run0 := by decide +kernel

private theorem box23068_6_gram23_run : box23068_6_gram15_right.bind (run row23068Orientation.signs 3 0x70324210b051) = box23068_6_gram23_run0 :=
  box23068_6_gram23_run0_eq

private def box23068_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram23_run0 0 0 1 11 (65857378870351) false).map Grid.toRows)
private def box23068_6_gram23_left : Option (Grid 12) := box23068_6_gram23_leftRows.map Grid.ofRows
private theorem box23068_6_gram23_left_eq : splitChild? row23068Orientation.signs box23068_6_gram23_run0 0 0 1 11 (65857378870351) false = box23068_6_gram23_left := by decide +kernel

private def box23068_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram23_run0 0 0 1 11 (65857378870351) true).map Grid.toRows)
private def box23068_6_gram23_right : Option (Grid 12) := box23068_6_gram23_rightRows.map Grid.ofRows
private theorem box23068_6_gram23_right_eq : splitChild? row23068Orientation.signs box23068_6_gram23_run0 0 0 1 11 (65857378870351) true = box23068_6_gram23_right := by decide +kernel

private def box23068_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram23_left.bind (run row23068Orientation.signs 9 0xb7967194a18454b191b0b960b460b310b051))).map Grid.toRows)
private def box23068_6_gram24_run0 : Option (Grid 12) := box23068_6_gram24_run0Rows.map Grid.ofRows
private theorem box23068_6_gram24_run0_eq : (box23068_6_gram23_left.bind (run row23068Orientation.signs 9 0xb7967194a18454b191b0b960b460b310b051)) = box23068_6_gram24_run0 := by decide +kernel

private theorem box23068_6_gram24_run : box23068_6_gram23_left.bind (run row23068Orientation.signs 9 0xb7967194a18454b191b0b960b460b310b051) = box23068_6_gram24_run0 :=
  box23068_6_gram24_run0_eq

private def box23068_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram24_run0 0 0 0 5 (195613790192630) false).map Grid.toRows)
private def box23068_6_gram24_left : Option (Grid 12) := box23068_6_gram24_leftRows.map Grid.ofRows
private theorem box23068_6_gram24_left_eq : splitChild? row23068Orientation.signs box23068_6_gram24_run0 0 0 0 5 (195613790192630) false = box23068_6_gram24_left := by decide +kernel

private def box23068_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram24_run0 0 0 0 5 (195613790192630) true).map Grid.toRows)
private def box23068_6_gram24_right : Option (Grid 12) := box23068_6_gram24_rightRows.map Grid.ofRows
private theorem box23068_6_gram24_right_eq : splitChild? row23068Orientation.signs box23068_6_gram24_run0 0 0 0 5 (195613790192630) true = box23068_6_gram24_right := by decide +kernel

private def box23068_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram24_left.bind (run row23068Orientation.signs 32 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321a3b8719442737432ba71b7514351432142977194a1847532713284b154b1439174319231423191b04390b46084303210713280b1b351b0514051325021505310))).map Grid.toRows)
private def box23068_6_gram25_run0 : Option (Grid 12) := box23068_6_gram25_run0Rows.map Grid.ofRows
private theorem box23068_6_gram25_run0_eq : (box23068_6_gram24_left.bind (run row23068Orientation.signs 32 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321a3b8719442737432ba71b7514351432142977194a1847532713284b154b1439174319231423191b04390b46084303210713280b1b351b0514051325021505310)) = box23068_6_gram25_run0 := by decide +kernel

private def box23068_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram25_run0.bind (run row23068Orientation.signs 19 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321))).map Grid.toRows)
private def box23068_6_gram25_run32 : Option (Grid 12) := box23068_6_gram25_run32Rows.map Grid.ofRows
private theorem box23068_6_gram25_run32_eq : (box23068_6_gram25_run0.bind (run row23068Orientation.signs 19 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321)) = box23068_6_gram25_run32 := by decide +kernel

private theorem box23068_6_gram25_run : box23068_6_gram24_left.bind (run row23068Orientation.signs 51 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321a3b8719442737432ba71b7514351432142977194a1847532713284b154b1439174319231423191b04390b46084303210713280b1b351b0514051325021505310) = box23068_6_gram25_run32 :=
  run_from_eq row23068Orientation.signs 32 19 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321a3b8719442737432ba71b7514351432142977194a1847532713284b154b1439174319231423191b04390b46084303210713280b1b351b0514051325021505310 box23068_6_gram25_run0_eq (box23068_6_gram25_run32_eq)

def box23068_6_gram25 : Tree 12 := .close 51 0xa273a24343a2a3424231732143214390a3b87194a27342737432ba71b7514051543173214321a3b8719442737432ba71b7514351432142977194a1847532713284b154b1439174319231423191b04390b46084303210713280b1b351b0514051325021505310
private theorem box23068_6_gram25_checked : box23068_6_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram25_run (by decide +kernel)

private def box23068_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram24_right.bind (run row23068Orientation.signs 32 0xa273a243327173214321a3b87194427374537532ba71b7515431732143213210719442734253215375327432713242b1b3514351b25142314350325021505310))).map Grid.toRows)
private def box23068_6_gram26_run0 : Option (Grid 12) := box23068_6_gram26_run0Rows.map Grid.ofRows
private theorem box23068_6_gram26_run0_eq : (box23068_6_gram24_right.bind (run row23068Orientation.signs 32 0xa273a243327173214321a3b87194427374537532ba71b7515431732143213210719442734253215375327432713242b1b3514351b25142314350325021505310)) = box23068_6_gram26_run0 := by decide +kernel

private theorem box23068_6_gram26_run : box23068_6_gram24_right.bind (run row23068Orientation.signs 32 0xa273a243327173214321a3b87194427374537532ba71b7515431732143213210719442734253215375327432713242b1b3514351b25142314350325021505310) = box23068_6_gram26_run0 :=
  box23068_6_gram26_run0_eq

def box23068_6_gram26 : Tree 12 := .close 32 0xa273a243327173214321a3b87194427374537532ba71b7515431732143213210719442734253215375327432713242b1b3514351b25142314350325021505310
private theorem box23068_6_gram26_checked : box23068_6_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram26_run (by decide +kernel)

def box23068_6_gram24 : Tree 12 := .split 9 0xb7967194a18454b191b0b960b460b310b051 0 5 (195613790192630) box23068_6_gram25 box23068_6_gram26
private theorem box23068_6_gram24_checked : box23068_6_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram24_run box23068_6_gram24_left_eq box23068_6_gram24_right_eq box23068_6_gram25_checked box23068_6_gram26_checked

private def box23068_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram23_right.bind (run row23068Orientation.signs 12 0x71947460b79654b191b07690b960b46085b1ba81b051b310))).map Grid.toRows)
private def box23068_6_gram27_run0 : Option (Grid 12) := box23068_6_gram27_run0Rows.map Grid.ofRows
private theorem box23068_6_gram27_run0_eq : (box23068_6_gram23_right.bind (run row23068Orientation.signs 12 0x71947460b79654b191b07690b960b46085b1ba81b051b310)) = box23068_6_gram27_run0 := by decide +kernel

private theorem box23068_6_gram27_run : box23068_6_gram23_right.bind (run row23068Orientation.signs 12 0x71947460b79654b191b07690b960b46085b1ba81b051b310) = box23068_6_gram27_run0 :=
  box23068_6_gram27_run0_eq

private def box23068_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram27_run0 0 0 0 5 (195613790192630) false).map Grid.toRows)
private def box23068_6_gram27_left : Option (Grid 12) := box23068_6_gram27_leftRows.map Grid.ofRows
private theorem box23068_6_gram27_left_eq : splitChild? row23068Orientation.signs box23068_6_gram27_run0 0 0 0 5 (195613790192630) false = box23068_6_gram27_left := by decide +kernel

private def box23068_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram27_run0 0 0 0 5 (195613790192630) true).map Grid.toRows)
private def box23068_6_gram27_right : Option (Grid 12) := box23068_6_gram27_rightRows.map Grid.ofRows
private theorem box23068_6_gram27_right_eq : splitChild? row23068Orientation.signs box23068_6_gram27_run0 0 0 0 5 (195613790192630) true = box23068_6_gram27_right := by decide +kernel

private def box23068_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram27_left.bind (run row23068Orientation.signs 32 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71b7517431923191b0b490b960b46084307194a18487536052b7327532713284b17431423165b0b4904390b460843032107132b351b251b0514051325021505310))).map Grid.toRows)
private def box23068_6_gram28_run0 : Option (Grid 12) := box23068_6_gram28_run0Rows.map Grid.ofRows
private theorem box23068_6_gram28_run0_eq : (box23068_6_gram27_left.bind (run row23068Orientation.signs 32 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71b7517431923191b0b490b960b46084307194a18487536052b7327532713284b17431423165b0b4904390b460843032107132b351b251b0514051325021505310)) = box23068_6_gram28_run0 := by decide +kernel

private def box23068_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram28_run0.bind (run row23068Orientation.signs 23 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71))).map Grid.toRows)
private def box23068_6_gram28_run32 : Option (Grid 12) := box23068_6_gram28_run32Rows.map Grid.ofRows
private theorem box23068_6_gram28_run32_eq : (box23068_6_gram28_run0.bind (run row23068Orientation.signs 23 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71)) = box23068_6_gram28_run32 := by decide +kernel

private theorem box23068_6_gram28_run : box23068_6_gram27_left.bind (run row23068Orientation.signs 55 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71b7517431923191b0b490b960b46084307194a18487536052b7327532713284b17431423165b0b4904390b460843032107132b351b251b0514051325021505310) = box23068_6_gram28_run32 :=
  run_from_eq row23068Orientation.signs 32 23 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71b7517431923191b0b490b960b46084307194a18487536052b7327532713284b17431423165b0b4904390b460843032107132b351b251b0514051325021505310 box23068_6_gram28_run0_eq (box23068_6_gram28_run32_eq)

def box23068_6_gram28 : Tree 12 := .close 55 0x732171a4a184a13284b1b4908430a3b8a273ba71b75140515431432143b0a3b842977194a18484b154b1b781ba71b7517431923191b0b490b960b46084307194a18487536052b7327532713284b17431423165b0b4904390b460843032107132b351b251b0514051325021505310
private theorem box23068_6_gram28_checked : box23068_6_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram28_run (by decide +kernel)

private def box23068_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram27_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132a2714321a3b87194a174a27342737453753254327132ba71b7515431732143217194a1844273753274327132435143b084303210a3b84297215380b1b351b05192314231325021505310))).map Grid.toRows)
private def box23068_6_gram29_run0 : Option (Grid 12) := box23068_6_gram29_run0Rows.map Grid.ofRows
private theorem box23068_6_gram29_run0_eq : (box23068_6_gram27_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132a2714321a3b87194a174a27342737453753254327132ba71b7515431732143217194a1844273753274327132435143b084303210a3b84297215380b1b351b05192314231325021505310)) = box23068_6_gram29_run0 := by decide +kernel

private def box23068_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram29_run0.bind (run row23068Orientation.signs 10 0xa14343a2a342a142a132a2714321a3b87194a174))).map Grid.toRows)
private def box23068_6_gram29_run32 : Option (Grid 12) := box23068_6_gram29_run32Rows.map Grid.ofRows
private theorem box23068_6_gram29_run32_eq : (box23068_6_gram29_run0.bind (run row23068Orientation.signs 10 0xa14343a2a342a142a132a2714321a3b87194a174)) = box23068_6_gram29_run32 := by decide +kernel

private theorem box23068_6_gram29_run : box23068_6_gram27_right.bind (run row23068Orientation.signs 42 0xa14343a2a342a142a132a2714321a3b87194a174a27342737453753254327132ba71b7515431732143217194a1844273753274327132435143b084303210a3b84297215380b1b351b05192314231325021505310) = box23068_6_gram29_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0xa14343a2a342a142a132a2714321a3b87194a174a27342737453753254327132ba71b7515431732143217194a1844273753274327132435143b084303210a3b84297215380b1b351b05192314231325021505310 box23068_6_gram29_run0_eq (box23068_6_gram29_run32_eq)

def box23068_6_gram29 : Tree 12 := .close 42 0xa14343a2a342a142a132a2714321a3b87194a174a27342737453753254327132ba71b7515431732143217194a1844273753274327132435143b084303210a3b84297215380b1b351b05192314231325021505310
private theorem box23068_6_gram29_checked : box23068_6_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram29_run (by decide +kernel)

def box23068_6_gram27 : Tree 12 := .split 12 0x71947460b79654b191b07690b960b46085b1ba81b051b310 0 5 (195613790192630) box23068_6_gram28 box23068_6_gram29
private theorem box23068_6_gram27_checked : box23068_6_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram27_run box23068_6_gram27_left_eq box23068_6_gram27_right_eq box23068_6_gram28_checked box23068_6_gram29_checked

def box23068_6_gram23 : Tree 12 := .split 3 0x70324210b051 1 11 (65857378870351) box23068_6_gram24 box23068_6_gram27
private theorem box23068_6_gram23_checked : box23068_6_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram23_run box23068_6_gram23_left_eq box23068_6_gram23_right_eq box23068_6_gram24_checked box23068_6_gram27_checked

def box23068_6_gram15 : Tree 12 := .split 1 0x8073 0 5 (184853645898218) box23068_6_gram16 box23068_6_gram23
theorem box23068_6_gram15_checked : box23068_6_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram15_run box23068_6_gram15_left_eq box23068_6_gram15_right_eq box23068_6_gram16_checked box23068_6_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

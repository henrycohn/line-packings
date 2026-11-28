module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

/-! # Gram checks for row 23068 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram26_right.bind (run row23068Orientation.signs 4 0xb796b960b310b051))).map Grid.toRows)
private def box23068_11_gram36_run0 : Option (Grid 12) := box23068_11_gram36_run0Rows.map Grid.ofRows
private theorem box23068_11_gram36_run0_eq : (box23068_11_gram26_right.bind (run row23068Orientation.signs 4 0xb796b960b310b051)) = box23068_11_gram36_run0 := by decide +kernel

private theorem box23068_11_gram36_run : box23068_11_gram26_right.bind (run row23068Orientation.signs 4 0xb796b960b310b051) = box23068_11_gram36_run0 :=
  box23068_11_gram36_run0_eq

private def box23068_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram36_run0 0 0 0 5 (175995856873267) false).map Grid.toRows)
private def box23068_11_gram36_left : Option (Grid 12) := box23068_11_gram36_leftRows.map Grid.ofRows
private theorem box23068_11_gram36_left_eq : splitChild? row23068Orientation.signs box23068_11_gram36_run0 0 0 0 5 (175995856873267) false = box23068_11_gram36_left := by decide +kernel

private def box23068_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram36_run0 0 0 0 5 (175995856873267) true).map Grid.toRows)
private def box23068_11_gram36_right : Option (Grid 12) := box23068_11_gram36_rightRows.map Grid.ofRows
private theorem box23068_11_gram36_right_eq : splitChild? row23068Orientation.signs box23068_11_gram36_run0 0 0 0 5 (175995856873267) true = box23068_11_gram36_right := by decide +kernel

private def box23068_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram36_left.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1b751b251405164902130321071947532713254b191b0b490b960b46074606052b732b251405165b021307620321061b5703254b1b351b051b460325021505310))).map Grid.toRows)
private def box23068_11_gram37_run0 : Option (Grid 12) := box23068_11_gram37_run0Rows.map Grid.ofRows
private theorem box23068_11_gram37_run0_eq : (box23068_11_gram36_left.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1b751b251405164902130321071947532713254b191b0b490b960b46074606052b732b251405165b021307620321061b5703254b1b351b051b460325021505310)) = box23068_11_gram37_run0 := by decide +kernel

private def box23068_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram37_run0.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1))).map Grid.toRows)
private def box23068_11_gram37_run32 : Option (Grid 12) := box23068_11_gram37_run32Rows.map Grid.ofRows
private theorem box23068_11_gram37_run32_eq : (box23068_11_gram37_run0.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1)) = box23068_11_gram37_run32 := by decide +kernel

private def box23068_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram37_run32.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194))).map Grid.toRows)
private def box23068_11_gram37_run64 : Option (Grid 12) := box23068_11_gram37_run64Rows.map Grid.ofRows
private theorem box23068_11_gram37_run64_eq : (box23068_11_gram37_run32.bind (run row23068Orientation.signs 32 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194)) = box23068_11_gram37_run64 := by decide +kernel

private def box23068_11_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram37_run64.bind (run row23068Orientation.signs 18 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b460))).map Grid.toRows)
private def box23068_11_gram37_run96 : Option (Grid 12) := box23068_11_gram37_run96Rows.map Grid.ofRows
private theorem box23068_11_gram37_run96_eq : (box23068_11_gram37_run64.bind (run row23068Orientation.signs 18 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b460)) = box23068_11_gram37_run96 := by decide +kernel

private theorem box23068_11_gram37_run : box23068_11_gram36_left.bind (run row23068Orientation.signs 114 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1b751b251405164902130321071947532713254b191b0b490b960b46074606052b732b251405165b021307620321061b5703254b1b351b051b460325021505310) = box23068_11_gram37_run96 :=
  run_from_eq row23068Orientation.signs 32 82 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1b751b251405164902130321071947532713254b191b0b490b960b46074606052b732b251405165b021307620321061b5703254b1b351b051b460325021505310 box23068_11_gram37_run0_eq (run_from_eq row23068Orientation.signs 32 50 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1 box23068_11_gram37_run32_eq (run_from_eq row23068Orientation.signs 32 18 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194 box23068_11_gram37_run64_eq (box23068_11_gram37_run96_eq)))

private def box23068_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram37_run96 0 0 1 11 (76067607855847) false).map Grid.toRows)
private def box23068_11_gram37_left : Option (Grid 12) := box23068_11_gram37_leftRows.map Grid.ofRows
private theorem box23068_11_gram37_left_eq : splitChild? row23068Orientation.signs box23068_11_gram37_run96 0 0 1 11 (76067607855847) false = box23068_11_gram37_left := by decide +kernel

private def box23068_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram37_run96 0 0 1 11 (76067607855847) true).map Grid.toRows)
private def box23068_11_gram37_right : Option (Grid 12) := box23068_11_gram37_rightRows.map Grid.ofRows
private theorem box23068_11_gram37_right_eq : splitChild? row23068Orientation.signs box23068_11_gram37_run96 0 0 1 11 (76067607855847) true = box23068_11_gram37_right := by decide +kernel

private def box23068_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram37_left.bind (run row23068Orientation.signs 32 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490b460a3b8a1b47194a683a2736352b73286b174b154b1ba71b751405161b0b460b310b210a3b8a1b47194b73274b154b1ba71b751b351b251b05140516490b460))).map Grid.toRows)
private def box23068_11_gram38_run0 : Option (Grid 12) := box23068_11_gram38_run0Rows.map Grid.ofRows
private theorem box23068_11_gram38_run0_eq : (box23068_11_gram37_left.bind (run row23068Orientation.signs 32 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490b460a3b8a1b47194a683a2736352b73286b174b154b1ba71b751405161b0b460b310b210a3b8a1b47194b73274b154b1ba71b751b351b251b05140516490b460)) = box23068_11_gram38_run0 := by decide +kernel

private def box23068_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram38_run0.bind (run row23068Orientation.signs 32 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490))).map Grid.toRows)
private def box23068_11_gram38_run32 : Option (Grid 12) := box23068_11_gram38_run32Rows.map Grid.ofRows
private theorem box23068_11_gram38_run32_eq : (box23068_11_gram38_run0.bind (run row23068Orientation.signs 32 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490)) = box23068_11_gram38_run32 := by decide +kernel

private def box23068_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram38_run32.bind (run row23068Orientation.signs 1 0x7321))).map Grid.toRows)
private def box23068_11_gram38_run64 : Option (Grid 12) := box23068_11_gram38_run64Rows.map Grid.ofRows
private theorem box23068_11_gram38_run64_eq : (box23068_11_gram38_run32.bind (run row23068Orientation.signs 1 0x7321)) = box23068_11_gram38_run64 := by decide +kernel

private theorem box23068_11_gram38_run : box23068_11_gram37_left.bind (run row23068Orientation.signs 65 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490b460a3b8a1b47194a683a2736352b73286b174b154b1ba71b751405161b0b460b310b210a3b8a1b47194b73274b154b1ba71b751b351b251b05140516490b460) = box23068_11_gram38_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490b460a3b8a1b47194a683a2736352b73286b174b154b1ba71b751405161b0b460b310b210a3b8a1b47194b73274b154b1ba71b751b351b251b05140516490b460 box23068_11_gram38_run0_eq (run_from_eq row23068Orientation.signs 32 1 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490 box23068_11_gram38_run32_eq (box23068_11_gram38_run64_eq))

def box23068_11_gram38 : Tree 12 := .close 65 0x732171a4a164a132a6b1ba81ba71b751b740a3b871a4a164a273ba32a132a6b1ba71b7514051b740a3b87194a164a273ba32a132a6b174b154b1ba71b75140516490b460a3b8a1b47194a683a2736352b73286b174b154b1ba71b751405161b0b460b310b210a3b8a1b47194b73274b154b1ba71b751b351b251b05140516490b460
private theorem box23068_11_gram38_checked : box23068_11_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram38_run (by decide +kernel)

private def box23068_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram37_right.bind (run row23068Orientation.signs 32 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194a273ba32a13274b1b7516490b460b740a3b87194a683a27386b174b1ba71b751405161b06490b310a3b8a1b471946352b73274b154b1ba71b751b351b251b051))).map Grid.toRows)
private def box23068_11_gram39_run0 : Option (Grid 12) := box23068_11_gram39_run0Rows.map Grid.ofRows
private theorem box23068_11_gram39_run0_eq : (box23068_11_gram37_right.bind (run row23068Orientation.signs 32 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194a273ba32a13274b1b7516490b460b740a3b87194a683a27386b174b1ba71b751405161b06490b310a3b8a1b471946352b73274b154b1ba71b751b351b251b051)) = box23068_11_gram39_run0 := by decide +kernel

private def box23068_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram39_run0.bind (run row23068Orientation.signs 21 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194))).map Grid.toRows)
private def box23068_11_gram39_run32 : Option (Grid 12) := box23068_11_gram39_run32Rows.map Grid.ofRows
private theorem box23068_11_gram39_run32_eq : (box23068_11_gram39_run0.bind (run row23068Orientation.signs 21 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194)) = box23068_11_gram39_run32 := by decide +kernel

private theorem box23068_11_gram39_run : box23068_11_gram37_right.bind (run row23068Orientation.signs 53 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194a273ba32a13274b1b7516490b460b740a3b87194a683a27386b174b1ba71b751405161b06490b310a3b8a1b471946352b73274b154b1ba71b751b351b251b051) = box23068_11_gram39_run32 :=
  run_from_eq row23068Orientation.signs 32 21 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194a273ba32a13274b1b7516490b460b740a3b87194a683a27386b174b1ba71b751405161b06490b310a3b8a1b471946352b73274b154b1ba71b751b351b251b051 box23068_11_gram39_run0_eq (box23068_11_gram39_run32_eq)

def box23068_11_gram39 : Tree 12 := .close 53 0x71a4a174a173713274b1b781b7517321a3b871a4a16487a3ba32a132a6b1ba71b751b740a3b8a1b47194a273ba32a13274b1b7516490b460b740a3b87194a683a27386b174b1ba71b751405161b06490b310a3b8a1b471946352b73274b154b1ba71b751b351b251b051
private theorem box23068_11_gram39_checked : box23068_11_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram39_run (by decide +kernel)

def box23068_11_gram37 : Tree 12 := .split 114 0xa1b4719474b154b1ba71b75140516490b460a1b4719474b154b1ba71b75140516490b4603210a1b47194b7327532713274b154b1ba71b751b25140516490b46021303210a1b4719475327132703274b154b1ba71b75140516490b46021303210a1b47194b7327532713274b154b1ba71b751b2514051b46021303210a1b47194b7327532713274b154b1ba71b751b2516490b46021303210a1b47194b7327532713274b1b751b251405164902130321071947532713254b191b0b490b960b46074606052b732b251405165b021307620321061b5703254b1b351b051b460325021505310 1 11 (76067607855847) box23068_11_gram38 box23068_11_gram39
private theorem box23068_11_gram37_checked : box23068_11_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram37_run box23068_11_gram37_left_eq box23068_11_gram37_right_eq box23068_11_gram38_checked box23068_11_gram39_checked

private def box23068_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram36_right.bind (run row23068Orientation.signs 11 0x75327132703232102130321061b5605265b021505310))).map Grid.toRows)
private def box23068_11_gram40_run0 : Option (Grid 12) := box23068_11_gram40_run0Rows.map Grid.ofRows
private theorem box23068_11_gram40_run0_eq : (box23068_11_gram36_right.bind (run row23068Orientation.signs 11 0x75327132703232102130321061b5605265b021505310)) = box23068_11_gram40_run0 := by decide +kernel

private theorem box23068_11_gram40_run : box23068_11_gram36_right.bind (run row23068Orientation.signs 11 0x75327132703232102130321061b5605265b021505310) = box23068_11_gram40_run0 :=
  box23068_11_gram40_run0_eq

private def box23068_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram40_run0 0 0 1 11 (76067607855847) false).map Grid.toRows)
private def box23068_11_gram40_left : Option (Grid 12) := box23068_11_gram40_leftRows.map Grid.ofRows
private theorem box23068_11_gram40_left_eq : splitChild? row23068Orientation.signs box23068_11_gram40_run0 0 0 1 11 (76067607855847) false = box23068_11_gram40_left := by decide +kernel

private def box23068_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram40_run0 0 0 1 11 (76067607855847) true).map Grid.toRows)
private def box23068_11_gram40_right : Option (Grid 12) := box23068_11_gram40_rightRows.map Grid.ofRows
private theorem box23068_11_gram40_right_eq : splitChild? row23068Orientation.signs box23068_11_gram40_run0 0 0 1 11 (76067607855847) true = box23068_11_gram40_right := by decide +kernel

private def box23068_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram40_left.bind (run row23068Orientation.signs 32 0xa273a3b8ba71b7517194a184745384b154b14351b4904390b4604051b740843054b1b4904390405154b1b490b460405154b143b091b0b490b960b4607460b3108053b73285b1b351b251b051))).map Grid.toRows)
private def box23068_11_gram41_run0 : Option (Grid 12) := box23068_11_gram41_run0Rows.map Grid.ofRows
private theorem box23068_11_gram41_run0_eq : (box23068_11_gram40_left.bind (run row23068Orientation.signs 32 0xa273a3b8ba71b7517194a184745384b154b14351b4904390b4604051b740843054b1b4904390405154b1b490b460405154b143b091b0b490b960b4607460b3108053b73285b1b351b251b051)) = box23068_11_gram41_run0 := by decide +kernel

private def box23068_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram41_run0.bind (run row23068Orientation.signs 6 0xa273a3b8ba71b7517194a184))).map Grid.toRows)
private def box23068_11_gram41_run32 : Option (Grid 12) := box23068_11_gram41_run32Rows.map Grid.ofRows
private theorem box23068_11_gram41_run32_eq : (box23068_11_gram41_run0.bind (run row23068Orientation.signs 6 0xa273a3b8ba71b7517194a184)) = box23068_11_gram41_run32 := by decide +kernel

private theorem box23068_11_gram41_run : box23068_11_gram40_left.bind (run row23068Orientation.signs 38 0xa273a3b8ba71b7517194a184745384b154b14351b4904390b4604051b740843054b1b4904390405154b1b490b460405154b143b091b0b490b960b4607460b3108053b73285b1b351b251b051) = box23068_11_gram41_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0xa273a3b8ba71b7517194a184745384b154b14351b4904390b4604051b740843054b1b4904390405154b1b490b460405154b143b091b0b490b960b4607460b3108053b73285b1b351b251b051 box23068_11_gram41_run0_eq (box23068_11_gram41_run32_eq)

private def box23068_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram41_run32 0 0 0 5 (181366733064673) false).map Grid.toRows)
private def box23068_11_gram41_left : Option (Grid 12) := box23068_11_gram41_leftRows.map Grid.ofRows
private theorem box23068_11_gram41_left_eq : splitChild? row23068Orientation.signs box23068_11_gram41_run32 0 0 0 5 (181366733064673) false = box23068_11_gram41_left := by decide +kernel

private def box23068_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram41_run32 0 0 0 5 (181366733064673) true).map Grid.toRows)
private def box23068_11_gram41_right : Option (Grid 12) := box23068_11_gram41_rightRows.map Grid.ofRows
private theorem box23068_11_gram41_right_eq : splitChild? row23068Orientation.signs box23068_11_gram41_run32 0 0 0 5 (181366733064673) true = box23068_11_gram41_right := by decide +kernel

private def box23068_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram41_left.bind (run row23068Orientation.signs 32 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b73275327132703286b154b1ba71b7519231432191b061b0b49064904390b960b4603210a3b84297719474536052ba32b73275327132b3514351b251b05140519231325021505310))).map Grid.toRows)
private def box23068_11_gram42_run0 : Option (Grid 12) := box23068_11_gram42_run0Rows.map Grid.ofRows
private theorem box23068_11_gram42_run0_eq : (box23068_11_gram41_left.bind (run row23068Orientation.signs 32 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b73275327132703286b154b1ba71b7519231432191b061b0b49064904390b960b4603210a3b84297719474536052ba32b73275327132b3514351b251b05140519231325021505310)) = box23068_11_gram42_run0 := by decide +kernel

private def box23068_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram42_run0.bind (run row23068Orientation.signs 32 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b732753271327032))).map Grid.toRows)
private def box23068_11_gram42_run32 : Option (Grid 12) := box23068_11_gram42_run32Rows.map Grid.ofRows
private theorem box23068_11_gram42_run32_eq : (box23068_11_gram42_run0.bind (run row23068Orientation.signs 32 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b732753271327032)) = box23068_11_gram42_run32 := by decide +kernel

private def box23068_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram42_run32.bind (run row23068Orientation.signs 7 0x21a442a3a273427343a2a13274b1))).map Grid.toRows)
private def box23068_11_gram42_run64 : Option (Grid 12) := box23068_11_gram42_run64Rows.map Grid.ofRows
private theorem box23068_11_gram42_run64_eq : (box23068_11_gram42_run32.bind (run row23068Orientation.signs 7 0x21a442a3a273427343a2a13274b1)) = box23068_11_gram42_run64 := by decide +kernel

private theorem box23068_11_gram42_run : box23068_11_gram41_left.bind (run row23068Orientation.signs 71 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b73275327132703286b154b1ba71b7519231432191b061b0b49064904390b960b4603210a3b84297719474536052ba32b73275327132b3514351b251b05140519231325021505310) = box23068_11_gram42_run64 :=
  run_from_eq row23068Orientation.signs 32 39 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b73275327132703286b154b1ba71b7519231432191b061b0b49064904390b960b4603210a3b84297719474536052ba32b73275327132b3514351b251b05140519231325021505310 box23068_11_gram42_run0_eq (run_from_eq row23068Orientation.signs 32 7 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b732753271327032 box23068_11_gram42_run32_eq (box23068_11_gram42_run64_eq))

def box23068_11_gram42 : Tree 12 := .close 71 0x21a442a3a273427343a2a13274b1a2b1b7a1ba81ba71b75173214321b740a3b8429771a4a164a2737453a132a6b1ba71b751425140514321a6b8a3b84297a1b47194a2737453b73275327132703286b154b1ba71b7519231432191b061b0b49064904390b960b4603210a3b84297719474536052ba32b73275327132b3514351b251b05140519231325021505310
private theorem box23068_11_gram42_checked : box23068_11_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram42_run (by decide +kernel)

private def box23068_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram41_right.bind (run row23068Orientation.signs 32 0xa432425143215420a3b842a3a273a243ba714321a3b84297a1b4ba71b7519231423191b0b960b4603210429771947453b73275327132b3514351b251b051325021505310))).map Grid.toRows)
private def box23068_11_gram43_run0 : Option (Grid 12) := box23068_11_gram43_run0Rows.map Grid.ofRows
private theorem box23068_11_gram43_run0_eq : (box23068_11_gram41_right.bind (run row23068Orientation.signs 32 0xa432425143215420a3b842a3a273a243ba714321a3b84297a1b4ba71b7519231423191b0b960b4603210429771947453b73275327132b3514351b251b051325021505310)) = box23068_11_gram43_run0 := by decide +kernel

private def box23068_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram43_run0.bind (run row23068Orientation.signs 2 0xa4324251))).map Grid.toRows)
private def box23068_11_gram43_run32 : Option (Grid 12) := box23068_11_gram43_run32Rows.map Grid.ofRows
private theorem box23068_11_gram43_run32_eq : (box23068_11_gram43_run0.bind (run row23068Orientation.signs 2 0xa4324251)) = box23068_11_gram43_run32 := by decide +kernel

private theorem box23068_11_gram43_run : box23068_11_gram41_right.bind (run row23068Orientation.signs 34 0xa432425143215420a3b842a3a273a243ba714321a3b84297a1b4ba71b7519231423191b0b960b4603210429771947453b73275327132b3514351b251b051325021505310) = box23068_11_gram43_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0xa432425143215420a3b842a3a273a243ba714321a3b84297a1b4ba71b7519231423191b0b960b4603210429771947453b73275327132b3514351b251b051325021505310 box23068_11_gram43_run0_eq (box23068_11_gram43_run32_eq)

def box23068_11_gram43 : Tree 12 := .close 34 0xa432425143215420a3b842a3a273a243ba714321a3b84297a1b4ba71b7519231423191b0b960b4603210429771947453b73275327132b3514351b251b051325021505310
private theorem box23068_11_gram43_checked : box23068_11_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram43_run (by decide +kernel)

def box23068_11_gram41 : Tree 12 := .split 38 0xa273a3b8ba71b7517194a184745384b154b14351b4904390b4604051b740843054b1b4904390405154b1b490b460405154b143b091b0b490b960b4607460b3108053b73285b1b351b251b051 0 5 (181366733064673) box23068_11_gram42 box23068_11_gram43
private theorem box23068_11_gram41_checked : box23068_11_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram41_run box23068_11_gram41_left_eq box23068_11_gram41_right_eq box23068_11_gram42_checked box23068_11_gram43_checked

private def box23068_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram40_right.bind (run row23068Orientation.signs 32 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b471947453ba71b75143514051b740a1b47194745354b1ba71b7514351b4904390b4607194405154b143b091b0b490b960b460b310a184b732b351b251b0517460))).map Grid.toRows)
private def box23068_11_gram44_run0 : Option (Grid 12) := box23068_11_gram44_run0Rows.map Grid.ofRows
private theorem box23068_11_gram44_run0_eq : (box23068_11_gram40_right.bind (run row23068Orientation.signs 32 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b471947453ba71b75143514051b740a1b47194745354b1ba71b7514351b4904390b4607194405154b143b091b0b490b960b460b310a184b732b351b251b0517460)) = box23068_11_gram44_run0 := by decide +kernel

private def box23068_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram44_run0.bind (run row23068Orientation.signs 16 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b4))).map Grid.toRows)
private def box23068_11_gram44_run32 : Option (Grid 12) := box23068_11_gram44_run32Rows.map Grid.ofRows
private theorem box23068_11_gram44_run32_eq : (box23068_11_gram44_run0.bind (run row23068Orientation.signs 16 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b4)) = box23068_11_gram44_run32 := by decide +kernel

private theorem box23068_11_gram44_run : box23068_11_gram40_right.bind (run row23068Orientation.signs 48 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b471947453ba71b75143514051b740a1b47194745354b1ba71b7514351b4904390b4607194405154b143b091b0b490b960b460b310a184b732b351b251b0517460) = box23068_11_gram44_run32 :=
  run_from_eq row23068Orientation.signs 32 16 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b471947453ba71b75143514051b740a1b47194745354b1ba71b7514351b4904390b4607194405154b143b091b0b490b960b460b310a184b732b351b251b0517460 box23068_11_gram44_run0_eq (box23068_11_gram44_run32_eq)

private def box23068_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram44_run32 0 0 0 5 (181366733064673) false).map Grid.toRows)
private def box23068_11_gram44_left : Option (Grid 12) := box23068_11_gram44_leftRows.map Grid.ofRows
private theorem box23068_11_gram44_left_eq : splitChild? row23068Orientation.signs box23068_11_gram44_run32 0 0 0 5 (181366733064673) false = box23068_11_gram44_left := by decide +kernel

private def box23068_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram44_run32 0 0 0 5 (181366733064673) true).map Grid.toRows)
private def box23068_11_gram44_right : Option (Grid 12) := box23068_11_gram44_rightRows.map Grid.ofRows
private theorem box23068_11_gram44_right_eq : splitChild? row23068Orientation.signs box23068_11_gram44_run32 0 0 0 5 (181366733064673) true = box23068_11_gram44_right := by decide +kernel

private def box23068_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram44_left.bind (run row23068Orientation.signs 18 0x732171a4a194a132a9b8a3b898b3a273ba32b9603210a3b86052ba32b351b25121505310))).map Grid.toRows)
private def box23068_11_gram45_run0 : Option (Grid 12) := box23068_11_gram45_run0Rows.map Grid.ofRows
private theorem box23068_11_gram45_run0_eq : (box23068_11_gram44_left.bind (run row23068Orientation.signs 18 0x732171a4a194a132a9b8a3b898b3a273ba32b9603210a3b86052ba32b351b25121505310)) = box23068_11_gram45_run0 := by decide +kernel

private theorem box23068_11_gram45_run : box23068_11_gram44_left.bind (run row23068Orientation.signs 18 0x732171a4a194a132a9b8a3b898b3a273ba32b9603210a3b86052ba32b351b25121505310) = box23068_11_gram45_run0 :=
  box23068_11_gram45_run0_eq

def box23068_11_gram45 : Tree 12 := .close 18 0x732171a4a194a132a9b8a3b898b3a273ba32b9603210a3b86052ba32b351b25121505310
private theorem box23068_11_gram45_checked : box23068_11_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram45_run (by decide +kernel)

private def box23068_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram44_right.bind (run row23068Orientation.signs 32 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1ba71b7519231432191b0b490b960b7403210a3b84297a1b471947453ba3275327132703254b142b1b3514351b2514251b0519231b4904390b460325021505310))).map Grid.toRows)
private def box23068_11_gram46_run0 : Option (Grid 12) := box23068_11_gram46_run0Rows.map Grid.ofRows
private theorem box23068_11_gram46_run0_eq : (box23068_11_gram44_right.bind (run row23068Orientation.signs 32 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1ba71b7519231432191b0b490b960b7403210a3b84297a1b471947453ba3275327132703254b142b1b3514351b2514251b0519231b4904390b460325021505310)) = box23068_11_gram46_run0 := by decide +kernel

private def box23068_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram46_run0.bind (run row23068Orientation.signs 18 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1))).map Grid.toRows)
private def box23068_11_gram46_run32 : Option (Grid 12) := box23068_11_gram46_run32Rows.map Grid.ofRows
private theorem box23068_11_gram46_run32_eq : (box23068_11_gram46_run0.bind (run row23068Orientation.signs 18 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1)) = box23068_11_gram46_run32 := by decide +kernel

private theorem box23068_11_gram46_run : box23068_11_gram44_right.bind (run row23068Orientation.signs 50 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1ba71b7519231432191b0b490b960b7403210a3b84297a1b471947453ba3275327132703254b142b1b3514351b2514251b0519231b4904390b460325021505310) = box23068_11_gram46_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1ba71b7519231432191b0b490b960b7403210a3b84297a1b471947453ba3275327132703254b142b1b3514351b2514251b0519231b4904390b460325021505310 box23068_11_gram46_run0_eq (box23068_11_gram46_run32_eq)

def box23068_11_gram46 : Tree 12 := .close 50 0x521021a4a194a97442a3a273a24343a2a1324321a9b8a3b8429798b3a2737453753254b1ba71b7519231432191b0b490b960b7403210a3b84297a1b471947453ba3275327132703254b142b1b3514351b2514251b0519231b4904390b460325021505310
private theorem box23068_11_gram46_checked : box23068_11_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram46_run (by decide +kernel)

def box23068_11_gram44 : Tree 12 := .split 48 0xa3b8a273ba71b7514051a3b8a1b47194745354b1ba71b751b490b460b740a1b471947453ba71b75143514051b740a1b47194745354b1ba71b7514351b4904390b4607194405154b143b091b0b490b960b460b310a184b732b351b251b0517460 0 5 (181366733064673) box23068_11_gram45 box23068_11_gram46
private theorem box23068_11_gram44_checked : box23068_11_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram44_run box23068_11_gram44_left_eq box23068_11_gram44_right_eq box23068_11_gram45_checked box23068_11_gram46_checked

def box23068_11_gram40 : Tree 12 := .split 11 0x75327132703232102130321061b5605265b021505310 1 11 (76067607855847) box23068_11_gram41 box23068_11_gram44
private theorem box23068_11_gram40_checked : box23068_11_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram40_run box23068_11_gram40_left_eq box23068_11_gram40_right_eq box23068_11_gram41_checked box23068_11_gram44_checked

def box23068_11_gram36 : Tree 12 := .split 4 0xb796b960b310b051 0 5 (175995856873267) box23068_11_gram37 box23068_11_gram40
theorem box23068_11_gram36_checked : box23068_11_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram36_run box23068_11_gram36_left_eq box23068_11_gram36_right_eq box23068_11_gram37_checked box23068_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

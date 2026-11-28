module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

/-! # Gram checks for row 23068 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram30_left.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box23068_5_gram31_run0 : Option (Grid 12) := box23068_5_gram31_run0Rows.map Grid.ofRows
private theorem box23068_5_gram31_run0_eq : (box23068_5_gram30_left.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_5_gram31_run0 := by decide +kernel

private theorem box23068_5_gram31_run : box23068_5_gram30_left.bind (run row23068Orientation.signs 1 0x85b1) = box23068_5_gram31_run0 :=
  box23068_5_gram31_run0_eq

private def box23068_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram31_run0 0 0 0 5 (184471778013021) false).map Grid.toRows)
private def box23068_5_gram31_left : Option (Grid 12) := box23068_5_gram31_leftRows.map Grid.ofRows
private theorem box23068_5_gram31_left_eq : splitChild? row23068Orientation.signs box23068_5_gram31_run0 0 0 0 5 (184471778013021) false = box23068_5_gram31_left := by decide +kernel

private def box23068_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram31_run0 0 0 0 5 (184471778013021) true).map Grid.toRows)
private def box23068_5_gram31_right : Option (Grid 12) := box23068_5_gram31_rightRows.map Grid.ofRows
private theorem box23068_5_gram31_right_eq : splitChild? row23068Orientation.signs box23068_5_gram31_run0 0 0 0 5 (184471778013021) true = box23068_5_gram31_right := by decide +kernel

private def box23068_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram31_left.bind (run row23068Orientation.signs 32 0xb7a8719487532153b75275327132703274607640213032107094215321303210b46074609160764021303210215370324061b25161b064902130321061b5215360522130762065103210605221306510321061b02130321061b5b05121505310))).map Grid.toRows)
private def box23068_5_gram32_run0 : Option (Grid 12) := box23068_5_gram32_run0Rows.map Grid.ofRows
private theorem box23068_5_gram32_run0_eq : (box23068_5_gram31_left.bind (run row23068Orientation.signs 32 0xb7a8719487532153b75275327132703274607640213032107094215321303210b46074609160764021303210215370324061b25161b064902130321061b5215360522130762065103210605221306510321061b02130321061b5b05121505310)) = box23068_5_gram32_run0 := by decide +kernel

private def box23068_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram32_run0.bind (run row23068Orientation.signs 16 0xb7a8719487532153b75275327132703274607640213032107094215321303210))).map Grid.toRows)
private def box23068_5_gram32_run32 : Option (Grid 12) := box23068_5_gram32_run32Rows.map Grid.ofRows
private theorem box23068_5_gram32_run32_eq : (box23068_5_gram32_run0.bind (run row23068Orientation.signs 16 0xb7a8719487532153b75275327132703274607640213032107094215321303210)) = box23068_5_gram32_run32 := by decide +kernel

private theorem box23068_5_gram32_run : box23068_5_gram31_left.bind (run row23068Orientation.signs 48 0xb7a8719487532153b75275327132703274607640213032107094215321303210b46074609160764021303210215370324061b25161b064902130321061b5215360522130762065103210605221306510321061b02130321061b5b05121505310) = box23068_5_gram32_run32 :=
  run_from_eq row23068Orientation.signs 32 16 0xb7a8719487532153b75275327132703274607640213032107094215321303210b46074609160764021303210215370324061b25161b064902130321061b5215360522130762065103210605221306510321061b02130321061b5b05121505310 box23068_5_gram32_run0_eq (box23068_5_gram32_run32_eq)

private def box23068_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram32_run32 0 0 1 11 (95409058849771) false).map Grid.toRows)
private def box23068_5_gram32_left : Option (Grid 12) := box23068_5_gram32_leftRows.map Grid.ofRows
private theorem box23068_5_gram32_left_eq : splitChild? row23068Orientation.signs box23068_5_gram32_run32 0 0 1 11 (95409058849771) false = box23068_5_gram32_left := by decide +kernel

private def box23068_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram32_run32 0 0 1 11 (95409058849771) true).map Grid.toRows)
private def box23068_5_gram32_right : Option (Grid 12) := box23068_5_gram32_rightRows.map Grid.ofRows
private theorem box23068_5_gram32_right_eq : splitChild? row23068Orientation.signs box23068_5_gram32_run32 0 0 1 11 (95409058849771) true = box23068_5_gram32_right := by decide +kernel

private def box23068_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram32_left.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1ba71b7516490b460a3b8b7a8719474b1ba71b751a184b7a8719486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b5a184875386b185b1b051))).map Grid.toRows)
private def box23068_5_gram33_run0 : Option (Grid 12) := box23068_5_gram33_run0Rows.map Grid.ofRows
private theorem box23068_5_gram33_run0_eq : (box23068_5_gram32_left.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1ba71b7516490b460a3b8b7a8719474b1ba71b751a184b7a8719486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b5a184875386b185b1b051)) = box23068_5_gram33_run0 := by decide +kernel

private def box23068_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram33_run0.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1))).map Grid.toRows)
private def box23068_5_gram33_run32 : Option (Grid 12) := box23068_5_gram33_run32Rows.map Grid.ofRows
private theorem box23068_5_gram33_run32_eq : (box23068_5_gram33_run0.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1)) = box23068_5_gram33_run32 := by decide +kernel

private def box23068_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram33_run32.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8))).map Grid.toRows)
private def box23068_5_gram33_run64 : Option (Grid 12) := box23068_5_gram33_run64Rows.map Grid.ofRows
private theorem box23068_5_gram33_run64_eq : (box23068_5_gram33_run32.bind (run row23068Orientation.signs 32 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8)) = box23068_5_gram33_run64 := by decide +kernel

private def box23068_5_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram33_run64.bind (run row23068Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box23068_5_gram33_run96 : Option (Grid 12) := box23068_5_gram33_run96Rows.map Grid.ofRows
private theorem box23068_5_gram33_run96_eq : (box23068_5_gram33_run64.bind (run row23068Orientation.signs 1 0xa3b8)) = box23068_5_gram33_run96 := by decide +kernel

private theorem box23068_5_gram33_run : box23068_5_gram32_left.bind (run row23068Orientation.signs 97 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1ba71b7516490b460a3b8b7a8719474b1ba71b751a184b7a8719486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b5a184875386b185b1b051) = box23068_5_gram33_run96 :=
  run_from_eq row23068Orientation.signs 32 65 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1ba71b7516490b460a3b8b7a8719474b1ba71b751a184b7a8719486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b5a184875386b185b1b051 box23068_5_gram33_run0_eq (run_from_eq row23068Orientation.signs 32 33 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1 box23068_5_gram33_run32_eq (run_from_eq row23068Orientation.signs 32 1 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8 box23068_5_gram33_run64_eq (box23068_5_gram33_run96_eq)))

private def box23068_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram33_run96 0 0 0 5 (173705417729477) false).map Grid.toRows)
private def box23068_5_gram33_left : Option (Grid 12) := box23068_5_gram33_leftRows.map Grid.ofRows
private theorem box23068_5_gram33_left_eq : splitChild? row23068Orientation.signs box23068_5_gram33_run96 0 0 0 5 (173705417729477) false = box23068_5_gram33_left := by decide +kernel

private def box23068_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram33_run96 0 0 0 5 (173705417729477) true).map Grid.toRows)
private def box23068_5_gram33_right : Option (Grid 12) := box23068_5_gram33_rightRows.map Grid.ofRows
private theorem box23068_5_gram33_right_eq : splitChild? row23068Orientation.signs box23068_5_gram33_run96 0 0 0 5 (173705417729477) true = box23068_5_gram33_right := by decide +kernel

private def box23068_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram33_left.bind (run row23068Orientation.signs 32 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b185b165b174b142b18461b751b251923161b06490b460926021303210a3b8b7a84297a273875381536052ba3275327132b351b251b05140519231325021505310))).map Grid.toRows)
private def box23068_5_gram34_run0 : Option (Grid 12) := box23068_5_gram34_run0Rows.map Grid.ofRows
private theorem box23068_5_gram34_run0_eq : (box23068_5_gram33_left.bind (run row23068Orientation.signs 32 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b185b165b174b142b18461b751b251923161b06490b460926021303210a3b8b7a84297a273875381536052ba3275327132b351b251b05140519231325021505310)) = box23068_5_gram34_run0 := by decide +kernel

private def box23068_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram34_run0.bind (run row23068Orientation.signs 24 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b1))).map Grid.toRows)
private def box23068_5_gram34_run32 : Option (Grid 12) := box23068_5_gram34_run32Rows.map Grid.ofRows
private theorem box23068_5_gram34_run32_eq : (box23068_5_gram34_run0.bind (run row23068Orientation.signs 24 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b1)) = box23068_5_gram34_run32 := by decide +kernel

private theorem box23068_5_gram34_run : box23068_5_gram33_left.bind (run row23068Orientation.signs 56 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b185b165b174b142b18461b751b251923161b06490b460926021303210a3b8b7a84297a273875381536052ba3275327132b351b251b05140519231325021505310) = box23068_5_gram34_run32 :=
  run_from_eq row23068Orientation.signs 32 24 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b185b165b174b142b18461b751b251923161b06490b460926021303210a3b8b7a84297a273875381536052ba3275327132b351b251b05140519231325021505310 box23068_5_gram34_run0_eq (box23068_5_gram34_run32_eq)

def box23068_5_gram34 : Tree 12 := .close 56 0xa74174317321432174a884a74297a1b571a4a174a16487a3a683a573875343a2a6726352ba32a5327532a132713286b185b165b174b142b18461b751b251923161b06490b460926021303210a3b8b7a84297a273875381536052ba3275327132b351b251b05140519231325021505310
private theorem box23068_5_gram34_checked : box23068_5_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram34_run (by decide +kernel)

private def box23068_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram33_right.bind (run row23068Orientation.signs 32 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b174b142b1ba714061b751923161b0b490b9603210a3b8b7a884a742977194a18487a3a27387537532a132713274b1ba71b751b351b251b0514051325021505310))).map Grid.toRows)
private def box23068_5_gram35_run0 : Option (Grid 12) := box23068_5_gram35_run0Rows.map Grid.ofRows
private theorem box23068_5_gram35_run0_eq : (box23068_5_gram33_right.bind (run row23068Orientation.signs 32 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b174b142b1ba714061b751923161b0b490b9603210a3b8b7a884a742977194a18487a3a27387537532a132713274b1ba71b751b351b251b0514051325021505310)) = box23068_5_gram35_run0 := by decide +kernel

private def box23068_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram35_run0.bind (run row23068Orientation.signs 31 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b1))).map Grid.toRows)
private def box23068_5_gram35_run32 : Option (Grid 12) := box23068_5_gram35_run32Rows.map Grid.ofRows
private theorem box23068_5_gram35_run32_eq : (box23068_5_gram35_run0.bind (run row23068Orientation.signs 31 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b1)) = box23068_5_gram35_run32 := by decide +kernel

private theorem box23068_5_gram35_run : box23068_5_gram33_right.bind (run row23068Orientation.signs 63 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b174b142b1ba714061b751923161b0b490b9603210a3b8b7a884a742977194a18487a3a27387537532a132713274b1ba71b751b351b251b0514051325021505310) = box23068_5_gram35_run32 :=
  run_from_eq row23068Orientation.signs 32 31 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b174b142b1ba714061b751923161b0b490b9603210a3b8b7a884a742977194a18487a3a27387537532a132713274b1ba71b751b351b251b0514051325021505310 box23068_5_gram35_run0_eq (box23068_5_gram35_run32_eq)

def box23068_5_gram35 : Tree 12 := .close 63 0xa253a543a24343a2a34254b1b4714371a271b7517321432143b07490a3b8b7a84297a1b5a1b471a47094a18487a3a5738753a5327532a1327132703284b174b142b1ba714061b751923161b0b490b9603210a3b8b7a884a742977194a18487a3a27387537532a132713274b1ba71b751b351b251b0514051325021505310
private theorem box23068_5_gram35_checked : box23068_5_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram35_run (by decide +kernel)

def box23068_5_gram33 : Tree 12 := .split 97 0xa3b8b7a884a77194a18487a3a27374b154b1ba71b751a3b8b7a884a77194a18487a374b1ba718461b7516490b460a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b7514051a3b8b7a8719487a374b154b1ba71b751a3b8b7a8a1b4719487a374b1ba718461b751b460a3b8b7a8a1b4719487a374b1ba71b7516490b460a3b8b7a8719474b1ba71b751a184b7a8719486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b5a184875386b185b1b051 0 5 (173705417729477) box23068_5_gram34 box23068_5_gram35
private theorem box23068_5_gram33_checked : box23068_5_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram33_run box23068_5_gram33_left_eq box23068_5_gram33_right_eq box23068_5_gram34_checked box23068_5_gram35_checked

private def box23068_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram32_right.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b751745164905470b4607450a1b47194709486b174b154b14061b75161b06490b4609160b7a861b5719487537532713285b174b1ba814061b751b351b05161b021303210))).map Grid.toRows)
private def box23068_5_gram36_run0 : Option (Grid 12) := box23068_5_gram36_run0Rows.map Grid.ofRows
private theorem box23068_5_gram36_run0_eq : (box23068_5_gram32_right.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b751745164905470b4607450a1b47194709486b174b154b14061b75161b06490b4609160b7a861b5719487537532713285b174b1ba814061b751b351b05161b021303210)) = box23068_5_gram36_run0 := by decide +kernel

private def box23068_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram36_run0.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b7517451))).map Grid.toRows)
private def box23068_5_gram36_run32 : Option (Grid 12) := box23068_5_gram36_run32Rows.map Grid.ofRows
private theorem box23068_5_gram36_run32_eq : (box23068_5_gram36_run0.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b7517451)) = box23068_5_gram36_run32 := by decide +kernel

private def box23068_5_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram36_run32.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320))).map Grid.toRows)
private def box23068_5_gram36_run64 : Option (Grid 12) := box23068_5_gram36_run64Rows.map Grid.ofRows
private theorem box23068_5_gram36_run64_eq : (box23068_5_gram36_run32.bind (run row23068Orientation.signs 32 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320)) = box23068_5_gram36_run64 := by decide +kernel

private def box23068_5_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram36_run64.bind (run row23068Orientation.signs 3 0x504254b1b4a1))).map Grid.toRows)
private def box23068_5_gram36_run96 : Option (Grid 12) := box23068_5_gram36_run96Rows.map Grid.ofRows
private theorem box23068_5_gram36_run96_eq : (box23068_5_gram36_run64.bind (run row23068Orientation.signs 3 0x504254b1b4a1)) = box23068_5_gram36_run96 := by decide +kernel

private theorem box23068_5_gram36_run : box23068_5_gram32_right.bind (run row23068Orientation.signs 99 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b751745164905470b4607450a1b47194709486b174b154b14061b75161b06490b4609160b7a861b5719487537532713285b174b1ba814061b751b351b05161b021303210) = box23068_5_gram36_run96 :=
  run_from_eq row23068Orientation.signs 32 67 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b751745164905470b4607450a1b47194709486b174b154b14061b75161b06490b4609160b7a861b5719487537532713285b174b1ba814061b751b351b05161b021303210 box23068_5_gram36_run0_eq (run_from_eq row23068Orientation.signs 32 35 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b7517451 box23068_5_gram36_run32_eq (run_from_eq row23068Orientation.signs 32 3 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320 box23068_5_gram36_run64_eq (box23068_5_gram36_run96_eq)))

def box23068_5_gram36 : Tree 12 := .close 99 0x504254b1b4a1b481ba51a541542084a742a7a1b587a5a573a273a25387b1a5b1a581ba717320a3b8a1b87094a174a16475327132a6b1ba71b371b75140517490547042507320b7a8429771947094a16487a3a6b1ba71b7517490b740a3b8a1b47194ba714061b751745164905470b460b740a6b8b7a8a1b47194709454b1ba714061b751745164905470b4607450a1b47194709486b174b154b14061b75161b06490b4609160b7a861b5719487537532713285b174b1ba814061b751b351b05161b021303210
private theorem box23068_5_gram36_checked : box23068_5_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram36_run (by decide +kernel)

def box23068_5_gram32 : Tree 12 := .split 48 0xb7a8719487532153b75275327132703274607640213032107094215321303210b46074609160764021303210215370324061b25161b064902130321061b5215360522130762065103210605221306510321061b02130321061b5b05121505310 1 11 (95409058849771) box23068_5_gram33 box23068_5_gram36
private theorem box23068_5_gram32_checked : box23068_5_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram32_run box23068_5_gram32_left_eq box23068_5_gram32_right_eq box23068_5_gram33_checked box23068_5_gram36_checked

private def box23068_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram31_right.bind (run row23068Orientation.signs 11 0x75327132703232102153321021534210321021505310))).map Grid.toRows)
private def box23068_5_gram37_run0 : Option (Grid 12) := box23068_5_gram37_run0Rows.map Grid.ofRows
private theorem box23068_5_gram37_run0_eq : (box23068_5_gram31_right.bind (run row23068Orientation.signs 11 0x75327132703232102153321021534210321021505310)) = box23068_5_gram37_run0 := by decide +kernel

private theorem box23068_5_gram37_run : box23068_5_gram31_right.bind (run row23068Orientation.signs 11 0x75327132703232102153321021534210321021505310) = box23068_5_gram37_run0 :=
  box23068_5_gram37_run0_eq

private def box23068_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram37_run0 0 0 1 11 (95409058849771) false).map Grid.toRows)
private def box23068_5_gram37_left : Option (Grid 12) := box23068_5_gram37_leftRows.map Grid.ofRows
private theorem box23068_5_gram37_left_eq : splitChild? row23068Orientation.signs box23068_5_gram37_run0 0 0 1 11 (95409058849771) false = box23068_5_gram37_left := by decide +kernel

private def box23068_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram37_run0 0 0 1 11 (95409058849771) true).map Grid.toRows)
private def box23068_5_gram37_right : Option (Grid 12) := box23068_5_gram37_rightRows.map Grid.ofRows
private theorem box23068_5_gram37_right_eq : splitChild? row23068Orientation.signs box23068_5_gram37_run0 0 0 1 11 (95409058849771) true = box23068_5_gram37_right := by decide +kernel

private def box23068_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram37_left.bind (run row23068Orientation.signs 14 0x719474607632a184635254b1b78165b091b0b490b960875385b1b051))).map Grid.toRows)
private def box23068_5_gram38_run0 : Option (Grid 12) := box23068_5_gram38_run0Rows.map Grid.ofRows
private theorem box23068_5_gram38_run0_eq : (box23068_5_gram37_left.bind (run row23068Orientation.signs 14 0x719474607632a184635254b1b78165b091b0b490b960875385b1b051)) = box23068_5_gram38_run0 := by decide +kernel

private theorem box23068_5_gram38_run : box23068_5_gram37_left.bind (run row23068Orientation.signs 14 0x719474607632a184635254b1b78165b091b0b490b960875385b1b051) = box23068_5_gram38_run0 :=
  box23068_5_gram38_run0_eq

private def box23068_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram38_run0 0 0 0 5 (195238138296565) false).map Grid.toRows)
private def box23068_5_gram38_left : Option (Grid 12) := box23068_5_gram38_leftRows.map Grid.ofRows
private theorem box23068_5_gram38_left_eq : splitChild? row23068Orientation.signs box23068_5_gram38_run0 0 0 0 5 (195238138296565) false = box23068_5_gram38_left := by decide +kernel

private def box23068_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram38_run0 0 0 0 5 (195238138296565) true).map Grid.toRows)
private def box23068_5_gram38_right : Option (Grid 12) := box23068_5_gram38_rightRows.map Grid.ofRows
private theorem box23068_5_gram38_right_eq : splitChild? row23068Orientation.signs box23068_5_gram38_run0 0 0 0 5 (195238138296565) true = box23068_5_gram38_right := by decide +kernel

private def box23068_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram38_left.bind (run row23068Orientation.signs 32 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b7514051b490b960b460a3b8b7a87194a184875360527532713284b174b154b1ba71b751b46084303210b75365b275327132b351b251b05192314231325021505310))).map Grid.toRows)
private def box23068_5_gram39_run0 : Option (Grid 12) := box23068_5_gram39_run0Rows.map Grid.ofRows
private theorem box23068_5_gram39_run0_eq : (box23068_5_gram38_left.bind (run row23068Orientation.signs 32 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b7514051b490b960b460a3b8b7a87194a184875360527532713284b174b154b1ba71b751b46084303210b75365b275327132b351b251b05192314231325021505310)) = box23068_5_gram39_run0 := by decide +kernel

private def box23068_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram39_run0.bind (run row23068Orientation.signs 20 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b751))).map Grid.toRows)
private def box23068_5_gram39_run32 : Option (Grid 12) := box23068_5_gram39_run32Rows.map Grid.ofRows
private theorem box23068_5_gram39_run32_eq : (box23068_5_gram39_run0.bind (run row23068Orientation.signs 20 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b751)) = box23068_5_gram39_run32 := by decide +kernel

private theorem box23068_5_gram39_run : box23068_5_gram38_left.bind (run row23068Orientation.signs 52 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b7514051b490b960b460a3b8b7a87194a184875360527532713284b174b154b1ba71b751b46084303210b75365b275327132b351b251b05192314231325021505310) = box23068_5_gram39_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b7514051b490b960b460a3b8b7a87194a184875360527532713284b174b154b1ba71b751b46084303210b75365b275327132b351b251b05192314231325021505310 box23068_5_gram39_run0_eq (box23068_5_gram39_run32_eq)

def box23068_5_gram39 : Tree 12 := .close 52 0x21a442a3a2734273745343a27532a13254b143717321432143b0a3b842977194a27374b1ba71b7514051b490b960b460a3b8b7a87194a184875360527532713284b174b154b1ba71b751b46084303210b75365b275327132b351b251b05192314231325021505310
private theorem box23068_5_gram39_checked : box23068_5_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram39_run (by decide +kernel)

private def box23068_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram38_right.bind (run row23068Orientation.signs 32 0x21a4a17442a3a2734273a17374537153732143213210a3b87194427374532153753254b1ba714371b751435143b0b490b960b46032104297b753215375327132b351b05192314231325021505310))).map Grid.toRows)
private def box23068_5_gram40_run0 : Option (Grid 12) := box23068_5_gram40_run0Rows.map Grid.ofRows
private theorem box23068_5_gram40_run0_eq : (box23068_5_gram38_right.bind (run row23068Orientation.signs 32 0x21a4a17442a3a2734273a17374537153732143213210a3b87194427374532153753254b1ba714371b751435143b0b490b960b46032104297b753215375327132b351b05192314231325021505310)) = box23068_5_gram40_run0 := by decide +kernel

private def box23068_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram40_run0.bind (run row23068Orientation.signs 7 0x21a4a17442a3a2734273a1737453))).map Grid.toRows)
private def box23068_5_gram40_run32 : Option (Grid 12) := box23068_5_gram40_run32Rows.map Grid.ofRows
private theorem box23068_5_gram40_run32_eq : (box23068_5_gram40_run0.bind (run row23068Orientation.signs 7 0x21a4a17442a3a2734273a1737453)) = box23068_5_gram40_run32 := by decide +kernel

private theorem box23068_5_gram40_run : box23068_5_gram38_right.bind (run row23068Orientation.signs 39 0x21a4a17442a3a2734273a17374537153732143213210a3b87194427374532153753254b1ba714371b751435143b0b490b960b46032104297b753215375327132b351b05192314231325021505310) = box23068_5_gram40_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0x21a4a17442a3a2734273a17374537153732143213210a3b87194427374532153753254b1ba714371b751435143b0b490b960b46032104297b753215375327132b351b05192314231325021505310 box23068_5_gram40_run0_eq (box23068_5_gram40_run32_eq)

def box23068_5_gram40 : Tree 12 := .close 39 0x21a4a17442a3a2734273a17374537153732143213210a3b87194427374532153753254b1ba714371b751435143b0b490b960b46032104297b753215375327132b351b05192314231325021505310
private theorem box23068_5_gram40_checked : box23068_5_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram40_run (by decide +kernel)

def box23068_5_gram38 : Tree 12 := .split 14 0x719474607632a184635254b1b78165b091b0b490b960875385b1b051 0 5 (195238138296565) box23068_5_gram39 box23068_5_gram40
private theorem box23068_5_gram38_checked : box23068_5_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram38_run box23068_5_gram38_left_eq box23068_5_gram38_right_eq box23068_5_gram39_checked box23068_5_gram40_checked

private def box23068_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram37_right.bind (run row23068Orientation.signs 32 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1719474b1b751b7a861b57194a18484517460b73254b1b78191b061b0b490b960b460b260875385b1ba81b351b251b051))).map Grid.toRows)
private def box23068_5_gram41_run0 : Option (Grid 12) := box23068_5_gram41_run0Rows.map Grid.ofRows
private theorem box23068_5_gram41_run0_eq : (box23068_5_gram37_right.bind (run row23068Orientation.signs 32 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1719474b1b751b7a861b57194a18484517460b73254b1b78191b061b0b490b960b460b260875385b1ba81b351b251b051)) = box23068_5_gram41_run0 := by decide +kernel

private def box23068_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram41_run0.bind (run row23068Orientation.signs 29 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71))).map Grid.toRows)
private def box23068_5_gram41_run32 : Option (Grid 12) := box23068_5_gram41_run32Rows.map Grid.ofRows
private theorem box23068_5_gram41_run32_eq : (box23068_5_gram41_run0.bind (run row23068Orientation.signs 29 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71)) = box23068_5_gram41_run32 := by decide +kernel

private theorem box23068_5_gram41_run : box23068_5_gram37_right.bind (run row23068Orientation.signs 61 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1719474b1b751b7a861b57194a18484517460b73254b1b78191b061b0b490b960b460b260875385b1ba81b351b251b051) = box23068_5_gram41_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1719474b1b751b7a861b57194a18484517460b73254b1b78191b061b0b490b960b460b260875385b1ba81b351b251b051 box23068_5_gram41_run0_eq (box23068_5_gram41_run32_eq)

private def box23068_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram41_run32 0 0 0 5 (195238138296565) false).map Grid.toRows)
private def box23068_5_gram41_left : Option (Grid 12) := box23068_5_gram41_leftRows.map Grid.ofRows
private theorem box23068_5_gram41_left_eq : splitChild? row23068Orientation.signs box23068_5_gram41_run32 0 0 0 5 (195238138296565) false = box23068_5_gram41_left := by decide +kernel

private def box23068_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram41_run32 0 0 0 5 (195238138296565) true).map Grid.toRows)
private def box23068_5_gram41_right : Option (Grid 12) := box23068_5_gram41_rightRows.map Grid.ofRows
private theorem box23068_5_gram41_right_eq : splitChild? row23068Orientation.signs box23068_5_gram41_run32 0 0 0 5 (195238138296565) true = box23068_5_gram41_right := by decide +kernel

private def box23068_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram41_left.bind (run row23068Orientation.signs 32 0xb18585a4a5735473753284b154b1b4714371b7517321432143b0b490a3b8429771947532713274b1ba71b7519231b960b4603210b7a88753605275327132b351b05142503250215065105310))).map Grid.toRows)
private def box23068_5_gram42_run0 : Option (Grid 12) := box23068_5_gram42_run0Rows.map Grid.ofRows
private theorem box23068_5_gram42_run0_eq : (box23068_5_gram41_left.bind (run row23068Orientation.signs 32 0xb18585a4a5735473753284b154b1b4714371b7517321432143b0b490a3b8429771947532713274b1ba71b7519231b960b4603210b7a88753605275327132b351b05142503250215065105310)) = box23068_5_gram42_run0 := by decide +kernel

private def box23068_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram42_run0.bind (run row23068Orientation.signs 6 0xb18585a4a5735473753284b1))).map Grid.toRows)
private def box23068_5_gram42_run32 : Option (Grid 12) := box23068_5_gram42_run32Rows.map Grid.ofRows
private theorem box23068_5_gram42_run32_eq : (box23068_5_gram42_run0.bind (run row23068Orientation.signs 6 0xb18585a4a5735473753284b1)) = box23068_5_gram42_run32 := by decide +kernel

private theorem box23068_5_gram42_run : box23068_5_gram41_left.bind (run row23068Orientation.signs 38 0xb18585a4a5735473753284b154b1b4714371b7517321432143b0b490a3b8429771947532713274b1ba71b7519231b960b4603210b7a88753605275327132b351b05142503250215065105310) = box23068_5_gram42_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0xb18585a4a5735473753284b154b1b4714371b7517321432143b0b490a3b8429771947532713274b1ba71b7519231b960b4603210b7a88753605275327132b351b05142503250215065105310 box23068_5_gram42_run0_eq (box23068_5_gram42_run32_eq)

def box23068_5_gram42 : Tree 12 := .close 38 0xb18585a4a5735473753284b154b1b4714371b7517321432143b0b490a3b8429771947532713274b1ba71b7519231b960b4603210b7a88753605275327132b351b05142503250215065105310
private theorem box23068_5_gram42_checked : box23068_5_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram42_run (by decide +kernel)

private def box23068_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram41_right.bind (run row23068Orientation.signs 32 0xa273a243437132717321a3b8719442732153713274b1ba71b7514351732143b03210b7a842977194a273875321537532713274b1ba71b751b351b05192314231325021505310))).map Grid.toRows)
private def box23068_5_gram43_run0 : Option (Grid 12) := box23068_5_gram43_run0Rows.map Grid.ofRows
private theorem box23068_5_gram43_run0_eq : (box23068_5_gram41_right.bind (run row23068Orientation.signs 32 0xa273a243437132717321a3b8719442732153713274b1ba71b7514351732143b03210b7a842977194a273875321537532713274b1ba71b751b351b05192314231325021505310)) = box23068_5_gram43_run0 := by decide +kernel

private def box23068_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram43_run0.bind (run row23068Orientation.signs 3 0xa273a2434371))).map Grid.toRows)
private def box23068_5_gram43_run32 : Option (Grid 12) := box23068_5_gram43_run32Rows.map Grid.ofRows
private theorem box23068_5_gram43_run32_eq : (box23068_5_gram43_run0.bind (run row23068Orientation.signs 3 0xa273a2434371)) = box23068_5_gram43_run32 := by decide +kernel

private theorem box23068_5_gram43_run : box23068_5_gram41_right.bind (run row23068Orientation.signs 35 0xa273a243437132717321a3b8719442732153713274b1ba71b7514351732143b03210b7a842977194a273875321537532713274b1ba71b751b351b05192314231325021505310) = box23068_5_gram43_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0xa273a243437132717321a3b8719442732153713274b1ba71b7514351732143b03210b7a842977194a273875321537532713274b1ba71b751b351b05192314231325021505310 box23068_5_gram43_run0_eq (box23068_5_gram43_run32_eq)

def box23068_5_gram43 : Tree 12 := .close 35 0xa273a243437132717321a3b8719442732153713274b1ba71b7514351732143b03210b7a842977194a273875321537532713274b1ba71b751b351b05192314231325021505310
private theorem box23068_5_gram43_checked : box23068_5_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram43_run (by decide +kernel)

def box23068_5_gram41 : Tree 12 := .split 61 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1719474b1b751b7a861b57194a18484517460b73254b1b78191b061b0b490b960b460b260875385b1ba81b351b251b051 0 5 (195238138296565) box23068_5_gram42 box23068_5_gram43
private theorem box23068_5_gram41_checked : box23068_5_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram41_run box23068_5_gram41_left_eq box23068_5_gram41_right_eq box23068_5_gram42_checked box23068_5_gram43_checked

def box23068_5_gram37 : Tree 12 := .split 11 0x75327132703232102153321021534210321021505310 1 11 (95409058849771) box23068_5_gram38 box23068_5_gram41
private theorem box23068_5_gram37_checked : box23068_5_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram37_run box23068_5_gram37_left_eq box23068_5_gram37_right_eq box23068_5_gram38_checked box23068_5_gram41_checked

def box23068_5_gram31 : Tree 12 := .split 1 0x85b1 0 5 (184471778013021) box23068_5_gram32 box23068_5_gram37
theorem box23068_5_gram31_checked : box23068_5_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram31_run box23068_5_gram31_left_eq box23068_5_gram31_right_eq box23068_5_gram32_checked box23068_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.Bounds

/-! # Gram checks for row 23068 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram0_right.bind (run row23068Orientation.signs 17 0x502121303210b1852153213032102153213032102153213032102153ba8121303210))).map Grid.toRows)
private def box23068_7_gram32_run0 : Option (Grid 12) := box23068_7_gram32_run0Rows.map Grid.ofRows
private theorem box23068_7_gram32_run0_eq : (box23068_7_gram0_right.bind (run row23068Orientation.signs 17 0x502121303210b1852153213032102153213032102153213032102153ba8121303210)) = box23068_7_gram32_run0 := by decide +kernel

private theorem box23068_7_gram32_run : box23068_7_gram0_right.bind (run row23068Orientation.signs 17 0x502121303210b1852153213032102153213032102153213032102153ba8121303210) = box23068_7_gram32_run0 :=
  box23068_7_gram32_run0_eq

private def box23068_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram32_run0 0 0 0 5 (163724394340710) false).map Grid.toRows)
private def box23068_7_gram32_left : Option (Grid 12) := box23068_7_gram32_leftRows.map Grid.ofRows
private theorem box23068_7_gram32_left_eq : splitChild? row23068Orientation.signs box23068_7_gram32_run0 0 0 0 5 (163724394340710) false = box23068_7_gram32_left := by decide +kernel

private def box23068_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram32_run0 0 0 0 5 (163724394340710) true).map Grid.toRows)
private def box23068_7_gram32_right : Option (Grid 12) := box23068_7_gram32_rightRows.map Grid.ofRows
private theorem box23068_7_gram32_right_eq : splitChild? row23068Orientation.signs box23068_7_gram32_run0 0 0 0 5 (163724394340710) true = box23068_7_gram32_right := by decide +kernel

private def box23068_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram32_left.bind (run row23068Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23068_7_gram33_run0 : Option (Grid 12) := box23068_7_gram33_run0Rows.map Grid.ofRows
private theorem box23068_7_gram33_run0_eq : (box23068_7_gram32_left.bind (run row23068Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box23068_7_gram33_run0 := by decide +kernel

private theorem box23068_7_gram33_run : box23068_7_gram32_left.bind (run row23068Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box23068_7_gram33_run0 :=
  box23068_7_gram33_run0_eq

def box23068_7_gram33 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box23068_7_gram33_checked : box23068_7_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram33_run (by decide +kernel)

private def box23068_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram32_right.bind (run row23068Orientation.signs 2 0x70325310))).map Grid.toRows)
private def box23068_7_gram34_run0 : Option (Grid 12) := box23068_7_gram34_run0Rows.map Grid.ofRows
private theorem box23068_7_gram34_run0_eq : (box23068_7_gram32_right.bind (run row23068Orientation.signs 2 0x70325310)) = box23068_7_gram34_run0 := by decide +kernel

private theorem box23068_7_gram34_run : box23068_7_gram32_right.bind (run row23068Orientation.signs 2 0x70325310) = box23068_7_gram34_run0 :=
  box23068_7_gram34_run0_eq

private def box23068_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram34_run0 0 0 1 11 (110466892495962) false).map Grid.toRows)
private def box23068_7_gram34_left : Option (Grid 12) := box23068_7_gram34_leftRows.map Grid.ofRows
private theorem box23068_7_gram34_left_eq : splitChild? row23068Orientation.signs box23068_7_gram34_run0 0 0 1 11 (110466892495962) false = box23068_7_gram34_left := by decide +kernel

private def box23068_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram34_run0 0 0 1 11 (110466892495962) true).map Grid.toRows)
private def box23068_7_gram34_right : Option (Grid 12) := box23068_7_gram34_rightRows.map Grid.ofRows
private theorem box23068_7_gram34_right_eq : splitChild? row23068Orientation.signs box23068_7_gram34_run0 0 0 1 11 (110466892495962) true = box23068_7_gram34_right := by decide +kernel

private def box23068_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram34_left.bind (run row23068Orientation.signs 1 0x7120))).map Grid.toRows)
private def box23068_7_gram35_run0 : Option (Grid 12) := box23068_7_gram35_run0Rows.map Grid.ofRows
private theorem box23068_7_gram35_run0_eq : (box23068_7_gram34_left.bind (run row23068Orientation.signs 1 0x7120)) = box23068_7_gram35_run0 := by decide +kernel

private theorem box23068_7_gram35_run : box23068_7_gram34_left.bind (run row23068Orientation.signs 1 0x7120) = box23068_7_gram35_run0 :=
  box23068_7_gram35_run0_eq

private def box23068_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram35_run0 0 0 0 5 (185233882367343) false).map Grid.toRows)
private def box23068_7_gram35_left : Option (Grid 12) := box23068_7_gram35_leftRows.map Grid.ofRows
private theorem box23068_7_gram35_left_eq : splitChild? row23068Orientation.signs box23068_7_gram35_run0 0 0 0 5 (185233882367343) false = box23068_7_gram35_left := by decide +kernel

private def box23068_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram35_run0 0 0 0 5 (185233882367343) true).map Grid.toRows)
private def box23068_7_gram35_right : Option (Grid 12) := box23068_7_gram35_rightRows.map Grid.ofRows
private theorem box23068_7_gram35_right_eq : splitChild? row23068Orientation.signs box23068_7_gram35_run0 0 0 0 5 (185233882367343) true = box23068_7_gram35_right := by decide +kernel

private def box23068_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram35_left.bind (run row23068Orientation.signs 20 0xb7526052753271327032b251213065103210605221306510321061b561b021303210b05121505310))).map Grid.toRows)
private def box23068_7_gram36_run0 : Option (Grid 12) := box23068_7_gram36_run0Rows.map Grid.ofRows
private theorem box23068_7_gram36_run0_eq : (box23068_7_gram35_left.bind (run row23068Orientation.signs 20 0xb7526052753271327032b251213065103210605221306510321061b561b021303210b05121505310)) = box23068_7_gram36_run0 := by decide +kernel

private theorem box23068_7_gram36_run : box23068_7_gram35_left.bind (run row23068Orientation.signs 20 0xb7526052753271327032b251213065103210605221306510321061b561b021303210b05121505310) = box23068_7_gram36_run0 :=
  box23068_7_gram36_run0_eq

private def box23068_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram36_run0 0 0 1 11 (96025569524382) false).map Grid.toRows)
private def box23068_7_gram36_left : Option (Grid 12) := box23068_7_gram36_leftRows.map Grid.ofRows
private theorem box23068_7_gram36_left_eq : splitChild? row23068Orientation.signs box23068_7_gram36_run0 0 0 1 11 (96025569524382) false = box23068_7_gram36_left := by decide +kernel

private def box23068_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram36_run0 0 0 1 11 (96025569524382) true).map Grid.toRows)
private def box23068_7_gram36_right : Option (Grid 12) := box23068_7_gram36_rightRows.map Grid.ofRows
private theorem box23068_7_gram36_right_eq : splitChild? row23068Orientation.signs box23068_7_gram36_run0 0 0 1 11 (96025569524382) true = box23068_7_gram36_right := by decide +kernel

private def box23068_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram36_left.bind (run row23068Orientation.signs 25 0xba71b7a8ba71b7517194709474607640a18484614061649086b154b1b781406191b061b0b960b460b7a861b5875385b1b051))).map Grid.toRows)
private def box23068_7_gram37_run0 : Option (Grid 12) := box23068_7_gram37_run0Rows.map Grid.ofRows
private theorem box23068_7_gram37_run0_eq : (box23068_7_gram36_left.bind (run row23068Orientation.signs 25 0xba71b7a8ba71b7517194709474607640a18484614061649086b154b1b781406191b061b0b960b460b7a861b5875385b1b051)) = box23068_7_gram37_run0 := by decide +kernel

private theorem box23068_7_gram37_run : box23068_7_gram36_left.bind (run row23068Orientation.signs 25 0xba71b7a8ba71b7517194709474607640a18484614061649086b154b1b781406191b061b0b960b460b7a861b5875385b1b051) = box23068_7_gram37_run0 :=
  box23068_7_gram37_run0_eq

private def box23068_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram37_run0 0 0 0 5 (174479138354026) false).map Grid.toRows)
private def box23068_7_gram37_left : Option (Grid 12) := box23068_7_gram37_leftRows.map Grid.ofRows
private theorem box23068_7_gram37_left_eq : splitChild? row23068Orientation.signs box23068_7_gram37_run0 0 0 0 5 (174479138354026) false = box23068_7_gram37_left := by decide +kernel

private def box23068_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram37_run0 0 0 0 5 (174479138354026) true).map Grid.toRows)
private def box23068_7_gram37_right : Option (Grid 12) := box23068_7_gram37_rightRows.map Grid.ofRows
private theorem box23068_7_gram37_right_eq : splitChild? row23068Orientation.signs box23068_7_gram37_run0 0 0 0 5 (174479138354026) true = box23068_7_gram37_right := by decide +kernel

private def box23068_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram37_left.bind (run row23068Orientation.signs 32 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b4719470947532713286b154b1ba714061b751b251923191b061b0b4906490b960b4609260745021303210b7a87194709487536052753271327032b351b051b3217450325021505310))).map Grid.toRows)
private def box23068_7_gram38_run0 : Option (Grid 12) := box23068_7_gram38_run0Rows.map Grid.ofRows
private theorem box23068_7_gram38_run0_eq : (box23068_7_gram37_left.bind (run row23068Orientation.signs 32 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b4719470947532713286b154b1ba714061b751b251923191b061b0b4906490b960b4609260745021303210b7a87194709487536052753271327032b351b051b3217450325021505310)) = box23068_7_gram38_run0 := by decide +kernel

private def box23068_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram38_run0.bind (run row23068Orientation.signs 32 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b47194709475327132))).map Grid.toRows)
private def box23068_7_gram38_run32 : Option (Grid 12) := box23068_7_gram38_run32Rows.map Grid.ofRows
private theorem box23068_7_gram38_run32_eq : (box23068_7_gram38_run0.bind (run row23068Orientation.signs 32 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b47194709475327132)) = box23068_7_gram38_run32 := by decide +kernel

private def box23068_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram38_run32.bind (run row23068Orientation.signs 21 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490))).map Grid.toRows)
private def box23068_7_gram38_run64 : Option (Grid 12) := box23068_7_gram38_run64Rows.map Grid.ofRows
private theorem box23068_7_gram38_run64_eq : (box23068_7_gram38_run32.bind (run row23068Orientation.signs 21 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490)) = box23068_7_gram38_run64 := by decide +kernel

private theorem box23068_7_gram38_run : box23068_7_gram37_left.bind (run row23068Orientation.signs 85 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b4719470947532713286b154b1ba714061b751b251923191b061b0b4906490b960b4609260745021303210b7a87194709487536052753271327032b351b051b3217450325021505310) = box23068_7_gram38_run64 :=
  run_from_eq row23068Orientation.signs 32 53 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b4719470947532713286b154b1ba714061b751b251923191b061b0b4906490b960b4609260745021303210b7a87194709487536052753271327032b351b051b3217450325021505310 box23068_7_gram38_run0_eq (run_from_eq row23068Orientation.signs 32 21 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b47194709475327132 box23068_7_gram38_run32_eq (box23068_7_gram38_run64_eq))

def box23068_7_gram38 : Tree 12 := .close 85 0x81b5817585a471a4a17487a3a573745343a2a3427532a1327132a5815471846142515421732143217490649021303210a3b8a1b47194a2734273745375327132703242b1ba71b75143514051b32143215470b460213043103210a3b8b7a84297a1b4719470947532713286b154b1ba714061b751b251923191b061b0b4906490b960b4609260745021303210b7a87194709487536052753271327032b351b051b3217450325021505310
private theorem box23068_7_gram38_checked : box23068_7_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram38_run (by decide +kernel)

private def box23068_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram37_right.bind (run row23068Orientation.signs 32 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71b7514051b490a3b8b7a8a1b4719487537532713274b154b1ba714061b75191b061b0b490b960b4603210b7a87194875375327132b351b0517450325021505310))).map Grid.toRows)
private def box23068_7_gram39_run0 : Option (Grid 12) := box23068_7_gram39_run0Rows.map Grid.ofRows
private theorem box23068_7_gram39_run0_eq : (box23068_7_gram37_right.bind (run row23068Orientation.signs 32 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71b7514051b490a3b8b7a8a1b4719487537532713274b154b1ba714061b75191b061b0b490b960b4603210b7a87194875375327132b351b0517450325021505310)) = box23068_7_gram39_run0 := by decide +kernel

private def box23068_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram39_run0.bind (run row23068Orientation.signs 23 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71))).map Grid.toRows)
private def box23068_7_gram39_run32 : Option (Grid 12) := box23068_7_gram39_run32Rows.map Grid.ofRows
private theorem box23068_7_gram39_run32_eq : (box23068_7_gram39_run0.bind (run row23068Orientation.signs 23 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71)) = box23068_7_gram39_run32 := by decide +kernel

private theorem box23068_7_gram39_run : box23068_7_gram37_right.bind (run row23068Orientation.signs 55 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71b7514051b490a3b8b7a8a1b4719487537532713274b154b1ba714061b75191b061b0b490b960b4603210b7a87194875375327132b351b0517450325021505310) = box23068_7_gram39_run32 :=
  run_from_eq row23068Orientation.signs 32 23 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71b7514051b490a3b8b7a8a1b4719487537532713274b154b1ba714061b75191b061b0b490b960b4603210b7a87194875375327132b351b0517450325021505310 box23068_7_gram39_run0_eq (box23068_7_gram39_run32_eq)

def box23068_7_gram39 : Tree 12 := .close 55 0x7052753270325371327175317031732171a4a132a3b8a1b4a273ba71b751b490a3b8b7a8a1b4719487a374b1ba71b7514051b490a3b8b7a8a1b4719487537532713274b154b1ba714061b75191b061b0b490b960b4603210b7a87194875375327132b351b0517450325021505310
private theorem box23068_7_gram39_checked : box23068_7_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram39_run (by decide +kernel)

def box23068_7_gram37 : Tree 12 := .split 25 0xba71b7a8ba71b7517194709474607640a18484614061649086b154b1b781406191b061b0b960b460b7a861b5875385b1b051 0 5 (174479138354026) box23068_7_gram38 box23068_7_gram39
private theorem box23068_7_gram37_checked : box23068_7_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram37_run box23068_7_gram37_left_eq box23068_7_gram37_right_eq box23068_7_gram38_checked box23068_7_gram39_checked

private def box23068_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram36_right.bind (run row23068Orientation.signs 22 0xa5b8b7a871947094a18484614061b46074507094649091607450875385b154b1406161b0b46081b561b5b051))).map Grid.toRows)
private def box23068_7_gram40_run0 : Option (Grid 12) := box23068_7_gram40_run0Rows.map Grid.ofRows
private theorem box23068_7_gram40_run0_eq : (box23068_7_gram36_right.bind (run row23068Orientation.signs 22 0xa5b8b7a871947094a18484614061b46074507094649091607450875385b154b1406161b0b46081b561b5b051)) = box23068_7_gram40_run0 := by decide +kernel

private theorem box23068_7_gram40_run : box23068_7_gram36_right.bind (run row23068Orientation.signs 22 0xa5b8b7a871947094a18484614061b46074507094649091607450875385b154b1406161b0b46081b561b5b051) = box23068_7_gram40_run0 :=
  box23068_7_gram40_run0_eq

private def box23068_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram40_run0 0 0 0 5 (174479138354026) false).map Grid.toRows)
private def box23068_7_gram40_left : Option (Grid 12) := box23068_7_gram40_leftRows.map Grid.ofRows
private theorem box23068_7_gram40_left_eq : splitChild? row23068Orientation.signs box23068_7_gram40_run0 0 0 0 5 (174479138354026) false = box23068_7_gram40_left := by decide +kernel

private def box23068_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram40_run0 0 0 0 5 (174479138354026) true).map Grid.toRows)
private def box23068_7_gram40_right : Option (Grid 12) := box23068_7_gram40_rightRows.map Grid.ofRows
private theorem box23068_7_gram40_right_eq : splitChild? row23068Orientation.signs box23068_7_gram40_run0 0 0 0 5 (174479138354026) true = box23068_7_gram40_right := by decide +kernel

private def box23068_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram40_left.bind (run row23068Orientation.signs 32 0x40727462704274324051423176217321432154704270764021303210429776b543757194709475327132703254b14061b751923161b0749064905470b4609260745021303210719470946052753271327032b0517450325021505310))).map Grid.toRows)
private def box23068_7_gram41_run0 : Option (Grid 12) := box23068_7_gram41_run0Rows.map Grid.ofRows
private theorem box23068_7_gram41_run0_eq : (box23068_7_gram40_left.bind (run row23068Orientation.signs 32 0x40727462704274324051423176217321432154704270764021303210429776b543757194709475327132703254b14061b751923161b0749064905470b4609260745021303210719470946052753271327032b0517450325021505310)) = box23068_7_gram41_run0 := by decide +kernel

private def box23068_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram41_run0.bind (run row23068Orientation.signs 14 0x40727462704274324051423176217321432154704270764021303210))).map Grid.toRows)
private def box23068_7_gram41_run32 : Option (Grid 12) := box23068_7_gram41_run32Rows.map Grid.ofRows
private theorem box23068_7_gram41_run32_eq : (box23068_7_gram41_run0.bind (run row23068Orientation.signs 14 0x40727462704274324051423176217321432154704270764021303210)) = box23068_7_gram41_run32 := by decide +kernel

private theorem box23068_7_gram41_run : box23068_7_gram40_left.bind (run row23068Orientation.signs 46 0x40727462704274324051423176217321432154704270764021303210429776b543757194709475327132703254b14061b751923161b0749064905470b4609260745021303210719470946052753271327032b0517450325021505310) = box23068_7_gram41_run32 :=
  run_from_eq row23068Orientation.signs 32 14 0x40727462704274324051423176217321432154704270764021303210429776b543757194709475327132703254b14061b751923161b0749064905470b4609260745021303210719470946052753271327032b0517450325021505310 box23068_7_gram41_run0_eq (box23068_7_gram41_run32_eq)

def box23068_7_gram41 : Tree 12 := .close 46 0x40727462704274324051423176217321432154704270764021303210429776b543757194709475327132703254b14061b751923161b0749064905470b4609260745021303210719470946052753271327032b0517450325021505310
private theorem box23068_7_gram41_checked : box23068_7_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram41_run (by decide +kernel)

private def box23068_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram40_right.bind (run row23068Orientation.signs 32 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b47194427375327132703274b1ba714061b751435161b0b4905470b960b460b7403210b7a84297719470948753753271327032ba71b751b351b251b05192317450325021505310))).map Grid.toRows)
private def box23068_7_gram42_run0 : Option (Grid 12) := box23068_7_gram42_run0Rows.map Grid.ofRows
private theorem box23068_7_gram42_run0_eq : (box23068_7_gram40_right.bind (run row23068Orientation.signs 32 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b47194427375327132703274b1ba714061b751435161b0b4905470b960b460b7403210b7a84297719470948753753271327032ba71b751b351b251b05192317450325021505310)) = box23068_7_gram42_run0 := by decide +kernel

private def box23068_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram42_run0.bind (run row23068Orientation.signs 32 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b4719442737532))).map Grid.toRows)
private def box23068_7_gram42_run32 : Option (Grid 12) := box23068_7_gram42_run32Rows.map Grid.ofRows
private theorem box23068_7_gram42_run32_eq : (box23068_7_gram42_run0.bind (run row23068Orientation.signs 32 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b4719442737532)) = box23068_7_gram42_run32 := by decide +kernel

private def box23068_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram42_run32.bind (run row23068Orientation.signs 17 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1))).map Grid.toRows)
private def box23068_7_gram42_run64 : Option (Grid 12) := box23068_7_gram42_run64Rows.map Grid.ofRows
private theorem box23068_7_gram42_run64_eq : (box23068_7_gram42_run32.bind (run row23068Orientation.signs 17 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1)) = box23068_7_gram42_run64 := by decide +kernel

private theorem box23068_7_gram42_run : box23068_7_gram40_right.bind (run row23068Orientation.signs 81 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b47194427375327132703274b1ba714061b751435161b0b4905470b960b460b7403210b7a84297719470948753753271327032ba71b751b351b251b05192317450325021505310) = box23068_7_gram42_run64 :=
  run_from_eq row23068Orientation.signs 32 49 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b47194427375327132703274b1ba714061b751435161b0b4905470b960b460b7403210b7a84297719470948753753271327032ba71b751b351b251b05192317450325021505310 box23068_7_gram42_run0_eq (run_from_eq row23068Orientation.signs 32 17 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b4719442737532 box23068_7_gram42_run32_eq (box23068_7_gram42_run64_eq))

def box23068_7_gram42 : Tree 12 := .close 81 0xb185817585a471a4a174a5735473745343a27532a1327132a5b184b154b1a2b187a1a581ba71b471b7517451423173214321a3b8b7a8a1b543757194a17487a3a5735473a273427387b174b1ba714371b7514321b740a3b84375a1b47194427375327132703274b1ba714061b751435161b0b4905470b960b460b7403210b7a84297719470948753753271327032ba71b751b351b251b05192317450325021505310
private theorem box23068_7_gram42_checked : box23068_7_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram42_run (by decide +kernel)

def box23068_7_gram40 : Tree 12 := .split 22 0xa5b8b7a871947094a18484614061b46074507094649091607450875385b154b1406161b0b46081b561b5b051 0 5 (174479138354026) box23068_7_gram41 box23068_7_gram42
private theorem box23068_7_gram40_checked : box23068_7_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram40_run box23068_7_gram40_left_eq box23068_7_gram40_right_eq box23068_7_gram41_checked box23068_7_gram42_checked

def box23068_7_gram36 : Tree 12 := .split 20 0xb7526052753271327032b251213065103210605221306510321061b561b021303210b05121505310 1 11 (96025569524382) box23068_7_gram37 box23068_7_gram40
private theorem box23068_7_gram36_checked : box23068_7_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram36_run box23068_7_gram36_left_eq box23068_7_gram36_right_eq box23068_7_gram37_checked box23068_7_gram40_checked

private def box23068_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram35_right.bind (run row23068Orientation.signs 8 0x71327032421032102153715021505310))).map Grid.toRows)
private def box23068_7_gram43_run0 : Option (Grid 12) := box23068_7_gram43_run0Rows.map Grid.ofRows
private theorem box23068_7_gram43_run0_eq : (box23068_7_gram35_right.bind (run row23068Orientation.signs 8 0x71327032421032102153715021505310)) = box23068_7_gram43_run0 := by decide +kernel

private theorem box23068_7_gram43_run : box23068_7_gram35_right.bind (run row23068Orientation.signs 8 0x71327032421032102153715021505310) = box23068_7_gram43_run0 :=
  box23068_7_gram43_run0_eq

private def box23068_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram43_run0 0 0 1 11 (96025569524382) false).map Grid.toRows)
private def box23068_7_gram43_left : Option (Grid 12) := box23068_7_gram43_leftRows.map Grid.ofRows
private theorem box23068_7_gram43_left_eq : splitChild? row23068Orientation.signs box23068_7_gram43_run0 0 0 1 11 (96025569524382) false = box23068_7_gram43_left := by decide +kernel

private def box23068_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram43_run0 0 0 1 11 (96025569524382) true).map Grid.toRows)
private def box23068_7_gram43_right : Option (Grid 12) := box23068_7_gram43_rightRows.map Grid.ofRows
private theorem box23068_7_gram43_right_eq : splitChild? row23068Orientation.signs box23068_7_gram43_run0 0 0 1 11 (96025569524382) true = box23068_7_gram43_right := by decide +kernel

private def box23068_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram43_left.bind (run row23068Orientation.signs 15 0x719474607632635254b1b781805165b091b0b960b4608273875385b1b051))).map Grid.toRows)
private def box23068_7_gram44_run0 : Option (Grid 12) := box23068_7_gram44_run0Rows.map Grid.ofRows
private theorem box23068_7_gram44_run0_eq : (box23068_7_gram43_left.bind (run row23068Orientation.signs 15 0x719474607632635254b1b781805165b091b0b960b4608273875385b1b051)) = box23068_7_gram44_run0 := by decide +kernel

private theorem box23068_7_gram44_run : box23068_7_gram43_left.bind (run row23068Orientation.signs 15 0x719474607632635254b1b781805165b091b0b960b4608273875385b1b051) = box23068_7_gram44_run0 :=
  box23068_7_gram44_run0_eq

private def box23068_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram44_run0 0 0 0 5 (195988626380659) false).map Grid.toRows)
private def box23068_7_gram44_left : Option (Grid 12) := box23068_7_gram44_leftRows.map Grid.ofRows
private theorem box23068_7_gram44_left_eq : splitChild? row23068Orientation.signs box23068_7_gram44_run0 0 0 0 5 (195988626380659) false = box23068_7_gram44_left := by decide +kernel

private def box23068_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram44_run0 0 0 0 5 (195988626380659) true).map Grid.toRows)
private def box23068_7_gram44_right : Option (Grid 12) := box23068_7_gram44_rightRows.map Grid.ofRows
private theorem box23068_7_gram44_right_eq : splitChild? row23068Orientation.signs box23068_7_gram44_run0 0 0 0 5 (195988626380659) true = box23068_7_gram44_right := by decide +kernel

private def box23068_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram44_left.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490b960b460651061b57194a1848753825360527532713274b154b1b75165b061b0b490b46084303210b7538053b7327532713242b1b351b251b051325021505310))).map Grid.toRows)
private def box23068_7_gram45_run0 : Option (Grid 12) := box23068_7_gram45_run0Rows.map Grid.ofRows
private theorem box23068_7_gram45_run0_eq : (box23068_7_gram44_left.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490b960b460651061b57194a1848753825360527532713274b154b1b75165b061b0b490b46084303210b7538053b7327532713242b1b351b251b051325021505310)) = box23068_7_gram45_run0 := by decide +kernel

private def box23068_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram45_run0.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490))).map Grid.toRows)
private def box23068_7_gram45_run32 : Option (Grid 12) := box23068_7_gram45_run32Rows.map Grid.ofRows
private theorem box23068_7_gram45_run32_eq : (box23068_7_gram45_run0.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490)) = box23068_7_gram45_run32 := by decide +kernel

private def box23068_7_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram45_run32.bind (run row23068Orientation.signs 16 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1))).map Grid.toRows)
private def box23068_7_gram45_run64 : Option (Grid 12) := box23068_7_gram45_run64Rows.map Grid.ofRows
private theorem box23068_7_gram45_run64_eq : (box23068_7_gram45_run32.bind (run row23068Orientation.signs 16 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1)) = box23068_7_gram45_run64 := by decide +kernel

private theorem box23068_7_gram45_run : box23068_7_gram44_left.bind (run row23068Orientation.signs 80 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490b960b460651061b57194a1848753825360527532713274b154b1b75165b061b0b490b46084303210b7538053b7327532713242b1b351b251b051325021505310) = box23068_7_gram45_run64 :=
  run_from_eq row23068Orientation.signs 32 48 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490b960b460651061b57194a1848753825360527532713274b154b1b75165b061b0b490b46084303210b7538053b7327532713242b1b351b251b051325021505310 box23068_7_gram45_run0_eq (run_from_eq row23068Orientation.signs 32 16 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490 box23068_7_gram45_run32_eq (box23068_7_gram45_run64_eq))

def box23068_7_gram45 : Tree 12 := .close 80 0x70527032327175317031732171a4a184a1328421a3b884a787a3a273427374b1ba714371b7514351a3b8b7a842977194a18487a384b174b154b1ba71b75143b0b490b960b4608430a3b8b7a87194a184605284b174b1ba71b75140519231b490b960b460651061b57194a1848753825360527532713274b154b1b75165b061b0b490b46084303210b7538053b7327532713242b1b351b251b051325021505310
private theorem box23068_7_gram45_checked : box23068_7_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram45_run (by decide +kernel)

private def box23068_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram44_right.bind (run row23068Orientation.signs 32 0x21a4a17442a3a273a1737453a24375327132732143213210a3b871945473a273427374532153ba714371b751732142977194a18474537532713254b14351923143b0b490b96084303210b7532153b351b0514231325021505310))).map Grid.toRows)
private def box23068_7_gram46_run0 : Option (Grid 12) := box23068_7_gram46_run0Rows.map Grid.ofRows
private theorem box23068_7_gram46_run0_eq : (box23068_7_gram44_right.bind (run row23068Orientation.signs 32 0x21a4a17442a3a273a1737453a24375327132732143213210a3b871945473a273427374532153ba714371b751732142977194a18474537532713254b14351923143b0b490b96084303210b7532153b351b0514231325021505310)) = box23068_7_gram46_run0 := by decide +kernel

private def box23068_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram46_run0.bind (run row23068Orientation.signs 13 0x21a4a17442a3a273a1737453a24375327132732143213210a3b8))).map Grid.toRows)
private def box23068_7_gram46_run32 : Option (Grid 12) := box23068_7_gram46_run32Rows.map Grid.ofRows
private theorem box23068_7_gram46_run32_eq : (box23068_7_gram46_run0.bind (run row23068Orientation.signs 13 0x21a4a17442a3a273a1737453a24375327132732143213210a3b8)) = box23068_7_gram46_run32 := by decide +kernel

private theorem box23068_7_gram46_run : box23068_7_gram44_right.bind (run row23068Orientation.signs 45 0x21a4a17442a3a273a1737453a24375327132732143213210a3b871945473a273427374532153ba714371b751732142977194a18474537532713254b14351923143b0b490b96084303210b7532153b351b0514231325021505310) = box23068_7_gram46_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x21a4a17442a3a273a1737453a24375327132732143213210a3b871945473a273427374532153ba714371b751732142977194a18474537532713254b14351923143b0b490b96084303210b7532153b351b0514231325021505310 box23068_7_gram46_run0_eq (box23068_7_gram46_run32_eq)

def box23068_7_gram46 : Tree 12 := .close 45 0x21a4a17442a3a273a1737453a24375327132732143213210a3b871945473a273427374532153ba714371b751732142977194a18474537532713254b14351923143b0b490b96084303210b7532153b351b0514231325021505310
private theorem box23068_7_gram46_checked : box23068_7_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram46_run (by decide +kernel)

def box23068_7_gram44 : Tree 12 := .split 15 0x719474607632635254b1b781805165b091b0b960b4608273875385b1b051 0 5 (195988626380659) box23068_7_gram45 box23068_7_gram46
private theorem box23068_7_gram44_checked : box23068_7_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram44_run box23068_7_gram44_left_eq box23068_7_gram44_right_eq box23068_7_gram45_checked box23068_7_gram46_checked

private def box23068_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram43_right.bind (run row23068Orientation.signs 21 0x719474607632a18463528451651085b154b1b78191b061b0b960b46082b581b561b585b1ba81b251b051))).map Grid.toRows)
private def box23068_7_gram47_run0 : Option (Grid 12) := box23068_7_gram47_run0Rows.map Grid.ofRows
private theorem box23068_7_gram47_run0_eq : (box23068_7_gram43_right.bind (run row23068Orientation.signs 21 0x719474607632a18463528451651085b154b1b78191b061b0b960b46082b581b561b585b1ba81b251b051)) = box23068_7_gram47_run0 := by decide +kernel

private theorem box23068_7_gram47_run : box23068_7_gram43_right.bind (run row23068Orientation.signs 21 0x719474607632a18463528451651085b154b1b78191b061b0b960b46082b581b561b585b1ba81b251b051) = box23068_7_gram47_run0 :=
  box23068_7_gram47_run0_eq

private def box23068_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram47_run0 0 0 0 5 (195988626380659) false).map Grid.toRows)
private def box23068_7_gram47_left : Option (Grid 12) := box23068_7_gram47_leftRows.map Grid.ofRows
private theorem box23068_7_gram47_left_eq : splitChild? row23068Orientation.signs box23068_7_gram47_run0 0 0 0 5 (195988626380659) false = box23068_7_gram47_left := by decide +kernel

private def box23068_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram47_run0 0 0 0 5 (195988626380659) true).map Grid.toRows)
private def box23068_7_gram47_right : Option (Grid 12) := box23068_7_gram47_rightRows.map Grid.ofRows
private theorem box23068_7_gram47_right_eq : splitChild? row23068Orientation.signs box23068_7_gram47_run0 0 0 0 5 (195988626380659) true = box23068_7_gram47_right := by decide +kernel

private def box23068_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram47_left.bind (run row23068Orientation.signs 32 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751435143b0b460b7a87194875382537532713274b154b1ba714061b751923161b0b4603210b7a861b587536052b73275327132b351b251b0513250215065105310))).map Grid.toRows)
private def box23068_7_gram48_run0 : Option (Grid 12) := box23068_7_gram48_run0Rows.map Grid.ofRows
private theorem box23068_7_gram48_run0_eq : (box23068_7_gram47_left.bind (run row23068Orientation.signs 32 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751435143b0b460b7a87194875382537532713274b154b1ba714061b751923161b0b4603210b7a861b587536052b73275327132b351b251b0513250215065105310)) = box23068_7_gram48_run0 := by decide +kernel

private def box23068_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram48_run0.bind (run row23068Orientation.signs 32 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751))).map Grid.toRows)
private def box23068_7_gram48_run32 : Option (Grid 12) := box23068_7_gram48_run32Rows.map Grid.ofRows
private theorem box23068_7_gram48_run32_eq : (box23068_7_gram48_run0.bind (run row23068Orientation.signs 32 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751)) = box23068_7_gram48_run32 := by decide +kernel

private def box23068_7_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram48_run32.bind (run row23068Orientation.signs 8 0xa54343a2a382a342a53282a1a581a281))).map Grid.toRows)
private def box23068_7_gram48_run64 : Option (Grid 12) := box23068_7_gram48_run64Rows.map Grid.ofRows
private theorem box23068_7_gram48_run64_eq : (box23068_7_gram48_run32.bind (run row23068Orientation.signs 8 0xa54343a2a382a342a53282a1a581a281)) = box23068_7_gram48_run64 := by decide +kernel

private theorem box23068_7_gram48_run : box23068_7_gram47_left.bind (run row23068Orientation.signs 72 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751435143b0b460b7a87194875382537532713274b154b1ba714061b751923161b0b4603210b7a861b587536052b73275327132b351b251b0513250215065105310) = box23068_7_gram48_run64 :=
  run_from_eq row23068Orientation.signs 32 40 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751435143b0b460b7a87194875382537532713274b154b1ba714061b751923161b0b4603210b7a861b587536052b73275327132b351b251b0513250215065105310 box23068_7_gram48_run0_eq (run_from_eq row23068Orientation.signs 32 8 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751 box23068_7_gram48_run32_eq (box23068_7_gram48_run64_eq))

def box23068_7_gram48 : Tree 12 := .close 72 0xa54343a2a382a342a53282a1a581a2815471a27142514321a3b8a1b57194a174a5735473a273427374537532713254b1ba71b4714371b751435173214321a5b8a3b8b7a84297719474b154b1ba71b751435143b0b460b7a87194875382537532713274b154b1ba714061b751923161b0b4603210b7a861b587536052b73275327132b351b251b0513250215065105310
private theorem box23068_7_gram48_checked : box23068_7_gram48.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram48_run (by decide +kernel)

private def box23068_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram47_right.bind (run row23068Orientation.signs 32 0x42a3a27342734253327173214321a3b87194547342737453ba714371b75173214321429771947453753271324351923143b0b4903210b7532153b351b051325021505310))).map Grid.toRows)
private def box23068_7_gram49_run0 : Option (Grid 12) := box23068_7_gram49_run0Rows.map Grid.ofRows
private theorem box23068_7_gram49_run0_eq : (box23068_7_gram47_right.bind (run row23068Orientation.signs 32 0x42a3a27342734253327173214321a3b87194547342737453ba714371b75173214321429771947453753271324351923143b0b4903210b7532153b351b051325021505310)) = box23068_7_gram49_run0 := by decide +kernel

private def box23068_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram49_run0.bind (run row23068Orientation.signs 2 0x42a3a273))).map Grid.toRows)
private def box23068_7_gram49_run32 : Option (Grid 12) := box23068_7_gram49_run32Rows.map Grid.ofRows
private theorem box23068_7_gram49_run32_eq : (box23068_7_gram49_run0.bind (run row23068Orientation.signs 2 0x42a3a273)) = box23068_7_gram49_run32 := by decide +kernel

private theorem box23068_7_gram49_run : box23068_7_gram47_right.bind (run row23068Orientation.signs 34 0x42a3a27342734253327173214321a3b87194547342737453ba714371b75173214321429771947453753271324351923143b0b4903210b7532153b351b051325021505310) = box23068_7_gram49_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x42a3a27342734253327173214321a3b87194547342737453ba714371b75173214321429771947453753271324351923143b0b4903210b7532153b351b051325021505310 box23068_7_gram49_run0_eq (box23068_7_gram49_run32_eq)

def box23068_7_gram49 : Tree 12 := .close 34 0x42a3a27342734253327173214321a3b87194547342737453ba714371b75173214321429771947453753271324351923143b0b4903210b7532153b351b051325021505310
private theorem box23068_7_gram49_checked : box23068_7_gram49.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram49_run (by decide +kernel)

def box23068_7_gram47 : Tree 12 := .split 21 0x719474607632a18463528451651085b154b1b78191b061b0b960b46082b581b561b585b1ba81b251b051 0 5 (195988626380659) box23068_7_gram48 box23068_7_gram49
private theorem box23068_7_gram47_checked : box23068_7_gram47.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram47_run box23068_7_gram47_left_eq box23068_7_gram47_right_eq box23068_7_gram48_checked box23068_7_gram49_checked

def box23068_7_gram43 : Tree 12 := .split 8 0x71327032421032102153715021505310 1 11 (96025569524382) box23068_7_gram44 box23068_7_gram47
private theorem box23068_7_gram43_checked : box23068_7_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram43_run box23068_7_gram43_left_eq box23068_7_gram43_right_eq box23068_7_gram44_checked box23068_7_gram47_checked

def box23068_7_gram35 : Tree 12 := .split 1 0x7120 0 5 (185233882367343) box23068_7_gram36 box23068_7_gram43
private theorem box23068_7_gram35_checked : box23068_7_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram35_run box23068_7_gram35_left_eq box23068_7_gram35_right_eq box23068_7_gram36_checked box23068_7_gram43_checked

private def box23068_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram34_right.bind (run row23068Orientation.signs 27 0xb78191407132406161b061b5b1857185875365b285b1b051b185b25385b1b3814381b251321081b5b185215385b1ba81712042103210))).map Grid.toRows)
private def box23068_7_gram50_run0 : Option (Grid 12) := box23068_7_gram50_run0Rows.map Grid.ofRows
private theorem box23068_7_gram50_run0_eq : (box23068_7_gram34_right.bind (run row23068Orientation.signs 27 0xb78191407132406161b061b5b1857185875365b285b1b051b185b25385b1b3814381b251321081b5b185215385b1ba81712042103210)) = box23068_7_gram50_run0 := by decide +kernel

private theorem box23068_7_gram50_run : box23068_7_gram34_right.bind (run row23068Orientation.signs 27 0xb78191407132406161b061b5b1857185875365b285b1b051b185b25385b1b3814381b251321081b5b185215385b1ba81712042103210) = box23068_7_gram50_run0 :=
  box23068_7_gram50_run0_eq

private def box23068_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram50_run0 0 0 0 5 (185233882367343) false).map Grid.toRows)
private def box23068_7_gram50_left : Option (Grid 12) := box23068_7_gram50_leftRows.map Grid.ofRows
private theorem box23068_7_gram50_left_eq : splitChild? row23068Orientation.signs box23068_7_gram50_run0 0 0 0 5 (185233882367343) false = box23068_7_gram50_left := by decide +kernel

private def box23068_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram50_run0 0 0 0 5 (185233882367343) true).map Grid.toRows)
private def box23068_7_gram50_right : Option (Grid 12) := box23068_7_gram50_rightRows.map Grid.ofRows
private theorem box23068_7_gram50_right_eq : splitChild? row23068Orientation.signs box23068_7_gram50_run0 0 0 0 5 (185233882367343) true = box23068_7_gram50_right := by decide +kernel

private def box23068_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram50_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_7_gram51_run0 : Option (Grid 12) := box23068_7_gram51_run0Rows.map Grid.ofRows
private theorem box23068_7_gram51_run0_eq : (box23068_7_gram50_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_7_gram51_run0 := by decide +kernel

private theorem box23068_7_gram51_run : box23068_7_gram50_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_7_gram51_run0 :=
  box23068_7_gram51_run0_eq

def box23068_7_gram51 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_7_gram51_checked : box23068_7_gram51.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram51_run (by decide +kernel)

private def box23068_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram50_right.bind (run row23068Orientation.signs 8 0x54b1b460a1844061916061b5b0516510))).map Grid.toRows)
private def box23068_7_gram52_run0 : Option (Grid 12) := box23068_7_gram52_run0Rows.map Grid.ofRows
private theorem box23068_7_gram52_run0_eq : (box23068_7_gram50_right.bind (run row23068Orientation.signs 8 0x54b1b460a1844061916061b5b0516510)) = box23068_7_gram52_run0 := by decide +kernel

private theorem box23068_7_gram52_run : box23068_7_gram50_right.bind (run row23068Orientation.signs 8 0x54b1b460a1844061916061b5b0516510) = box23068_7_gram52_run0 :=
  box23068_7_gram52_run0_eq

private def box23068_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram52_run0 0 0 0 5 (195988626380659) false).map Grid.toRows)
private def box23068_7_gram52_left : Option (Grid 12) := box23068_7_gram52_leftRows.map Grid.ofRows
private theorem box23068_7_gram52_left_eq : splitChild? row23068Orientation.signs box23068_7_gram52_run0 0 0 0 5 (195988626380659) false = box23068_7_gram52_left := by decide +kernel

private def box23068_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram52_run0 0 0 0 5 (195988626380659) true).map Grid.toRows)
private def box23068_7_gram52_right : Option (Grid 12) := box23068_7_gram52_rightRows.map Grid.ofRows
private theorem box23068_7_gram52_right_eq : splitChild? row23068Orientation.signs box23068_7_gram52_run0 0 0 0 5 (195988626380659) true = box23068_7_gram52_right := by decide +kernel

private def box23068_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram52_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_7_gram53_run0 : Option (Grid 12) := box23068_7_gram53_run0Rows.map Grid.ofRows
private theorem box23068_7_gram53_run0_eq : (box23068_7_gram52_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_7_gram53_run0 := by decide +kernel

private theorem box23068_7_gram53_run : box23068_7_gram52_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_7_gram53_run0 :=
  box23068_7_gram53_run0_eq

def box23068_7_gram53 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_7_gram53_checked : box23068_7_gram53.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram53_run (by decide +kernel)

private def box23068_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram52_right.bind (run row23068Orientation.signs 32 0x732171a8a174875374537532543271324371732143213210429771942153713274b1b75192b091b0b9603210b7a8719487537453b25375327132b261b3514351b0514231325021505310))).map Grid.toRows)
private def box23068_7_gram54_run0 : Option (Grid 12) := box23068_7_gram54_run0Rows.map Grid.ofRows
private theorem box23068_7_gram54_run0_eq : (box23068_7_gram52_right.bind (run row23068Orientation.signs 32 0x732171a8a174875374537532543271324371732143213210429771942153713274b1b75192b091b0b9603210b7a8719487537453b25375327132b261b3514351b0514231325021505310)) = box23068_7_gram54_run0 := by decide +kernel

private def box23068_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram54_run0.bind (run row23068Orientation.signs 5 0x732171a8a17487537453))).map Grid.toRows)
private def box23068_7_gram54_run32 : Option (Grid 12) := box23068_7_gram54_run32Rows.map Grid.ofRows
private theorem box23068_7_gram54_run32_eq : (box23068_7_gram54_run0.bind (run row23068Orientation.signs 5 0x732171a8a17487537453)) = box23068_7_gram54_run32 := by decide +kernel

private theorem box23068_7_gram54_run : box23068_7_gram52_right.bind (run row23068Orientation.signs 37 0x732171a8a174875374537532543271324371732143213210429771942153713274b1b75192b091b0b9603210b7a8719487537453b25375327132b261b3514351b0514231325021505310) = box23068_7_gram54_run32 :=
  run_from_eq row23068Orientation.signs 32 5 0x732171a8a174875374537532543271324371732143213210429771942153713274b1b75192b091b0b9603210b7a8719487537453b25375327132b261b3514351b0514231325021505310 box23068_7_gram54_run0_eq (box23068_7_gram54_run32_eq)

def box23068_7_gram54 : Tree 12 := .close 37 0x732171a8a174875374537532543271324371732143213210429771942153713274b1b75192b091b0b9603210b7a8719487537453b25375327132b261b3514351b0514231325021505310
private theorem box23068_7_gram54_checked : box23068_7_gram54.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram54_run (by decide +kernel)

def box23068_7_gram52 : Tree 12 := .split 8 0x54b1b460a1844061916061b5b0516510 0 5 (195988626380659) box23068_7_gram53 box23068_7_gram54
private theorem box23068_7_gram52_checked : box23068_7_gram52.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram52_run box23068_7_gram52_left_eq box23068_7_gram52_right_eq box23068_7_gram53_checked box23068_7_gram54_checked

def box23068_7_gram50 : Tree 12 := .split 27 0xb78191407132406161b061b5b1857185875365b285b1b051b185b25385b1b3814381b251321081b5b185215385b1ba81712042103210 0 5 (185233882367343) box23068_7_gram51 box23068_7_gram52
private theorem box23068_7_gram50_checked : box23068_7_gram50.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram50_run box23068_7_gram50_left_eq box23068_7_gram50_right_eq box23068_7_gram51_checked box23068_7_gram52_checked

def box23068_7_gram34 : Tree 12 := .split 2 0x70325310 1 11 (110466892495962) box23068_7_gram35 box23068_7_gram50
private theorem box23068_7_gram34_checked : box23068_7_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram34_run box23068_7_gram34_left_eq box23068_7_gram34_right_eq box23068_7_gram35_checked box23068_7_gram50_checked

def box23068_7_gram32 : Tree 12 := .split 17 0x502121303210b1852153213032102153213032102153213032102153ba8121303210 0 5 (163724394340710) box23068_7_gram33 box23068_7_gram34
theorem box23068_7_gram32_checked : box23068_7_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram32_run box23068_7_gram32_left_eq box23068_7_gram32_right_eq box23068_7_gram33_checked box23068_7_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

/-! # Gram checks for row 23068 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram39_left.bind (run row23068Orientation.signs 10 0x71327032213032102130321080b1b05121505310))).map Grid.toRows)
private def box23068_15_gram40_run0 : Option (Grid 12) := box23068_15_gram40_run0Rows.map Grid.ofRows
private theorem box23068_15_gram40_run0_eq : (box23068_15_gram39_left.bind (run row23068Orientation.signs 10 0x71327032213032102130321080b1b05121505310)) = box23068_15_gram40_run0 := by decide +kernel

private theorem box23068_15_gram40_run : box23068_15_gram39_left.bind (run row23068Orientation.signs 10 0x71327032213032102130321080b1b05121505310) = box23068_15_gram40_run0 :=
  box23068_15_gram40_run0_eq

private def box23068_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram40_run0 0 0 1 11 (64163738786295) false).map Grid.toRows)
private def box23068_15_gram40_left : Option (Grid 12) := box23068_15_gram40_leftRows.map Grid.ofRows
private theorem box23068_15_gram40_left_eq : splitChild? row23068Orientation.signs box23068_15_gram40_run0 0 0 1 11 (64163738786295) false = box23068_15_gram40_left := by decide +kernel

private def box23068_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram40_run0 0 0 1 11 (64163738786295) true).map Grid.toRows)
private def box23068_15_gram40_right : Option (Grid 12) := box23068_15_gram40_rightRows.map Grid.ofRows
private theorem box23068_15_gram40_right_eq : splitChild? row23068Orientation.signs box23068_15_gram40_run0 0 0 1 11 (64163738786295) true = box23068_15_gram40_right := by decide +kernel

private def box23068_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram40_left.bind (run row23068Orientation.signs 32 0x7094605286b165b1405161b06490605265b154b161b04390b4607460605265b161b07640605265b1405161b06490605265b154b161b0b46074606052405165b254b165b0b460b310b210805385b1b251b051))).map Grid.toRows)
private def box23068_15_gram41_run0 : Option (Grid 12) := box23068_15_gram41_run0Rows.map Grid.ofRows
private theorem box23068_15_gram41_run0_eq : (box23068_15_gram40_left.bind (run row23068Orientation.signs 32 0x7094605286b165b1405161b06490605265b154b161b04390b4607460605265b161b07640605265b1405161b06490605265b154b161b0b46074606052405165b254b165b0b460b310b210805385b1b251b051)) = box23068_15_gram41_run0 := by decide +kernel

private def box23068_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram41_run0.bind (run row23068Orientation.signs 9 0x7094605286b165b1405161b06490605265b1))).map Grid.toRows)
private def box23068_15_gram41_run32 : Option (Grid 12) := box23068_15_gram41_run32Rows.map Grid.ofRows
private theorem box23068_15_gram41_run32_eq : (box23068_15_gram41_run0.bind (run row23068Orientation.signs 9 0x7094605286b165b1405161b06490605265b1)) = box23068_15_gram41_run32 := by decide +kernel

private theorem box23068_15_gram41_run : box23068_15_gram40_left.bind (run row23068Orientation.signs 41 0x7094605286b165b1405161b06490605265b154b161b04390b4607460605265b161b07640605265b1405161b06490605265b154b161b0b46074606052405165b254b165b0b460b310b210805385b1b251b051) = box23068_15_gram41_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0x7094605286b165b1405161b06490605265b154b161b04390b4607460605265b161b07640605265b1405161b06490605265b154b161b0b46074606052405165b254b165b0b460b310b210805385b1b251b051 box23068_15_gram41_run0_eq (box23068_15_gram41_run32_eq)

private def box23068_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram41_run32 0 0 0 5 (172095489149643) false).map Grid.toRows)
private def box23068_15_gram41_left : Option (Grid 12) := box23068_15_gram41_leftRows.map Grid.ofRows
private theorem box23068_15_gram41_left_eq : splitChild? row23068Orientation.signs box23068_15_gram41_run32 0 0 0 5 (172095489149643) false = box23068_15_gram41_left := by decide +kernel

private def box23068_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram41_run32 0 0 0 5 (172095489149643) true).map Grid.toRows)
private def box23068_15_gram41_right : Option (Grid 12) := box23068_15_gram41_rightRows.map Grid.ofRows
private theorem box23068_15_gram41_right_eq : splitChild? row23068Orientation.signs box23068_15_gram41_run32 0 0 0 5 (172095489149643) true = box23068_15_gram41_right := by decide +kernel

private def box23068_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram41_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23068_15_gram42_run0 : Option (Grid 12) := box23068_15_gram42_run0Rows.map Grid.ofRows
private theorem box23068_15_gram42_run0_eq : (box23068_15_gram41_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150)) = box23068_15_gram42_run0 := by decide +kernel

private theorem box23068_15_gram42_run : box23068_15_gram41_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150) = box23068_15_gram42_run0 :=
  box23068_15_gram42_run0_eq

def box23068_15_gram42 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23068_15_gram42_checked : box23068_15_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram42_run (by decide +kernel)

private def box23068_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram41_right.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8b7626052b732703265b1ba71b25176b061b02130321071947094a184a672b7626052b73265b18461b351b251b05191b061b06490b96074602150764084305310))).map Grid.toRows)
private def box23068_15_gram43_run0 : Option (Grid 12) := box23068_15_gram43_run0Rows.map Grid.ofRows
private theorem box23068_15_gram43_run0_eq : (box23068_15_gram41_right.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8b7626052b732703265b1ba71b25176b061b02130321071947094a184a672b7626052b73265b18461b351b251b05191b061b06490b96074602150764084305310)) = box23068_15_gram43_run0 := by decide +kernel

private def box23068_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram43_run0.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8))).map Grid.toRows)
private def box23068_15_gram43_run32 : Option (Grid 12) := box23068_15_gram43_run32Rows.map Grid.ofRows
private theorem box23068_15_gram43_run32_eq : (box23068_15_gram43_run0.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8)) = box23068_15_gram43_run32 := by decide +kernel

private def box23068_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram43_run32.bind (run row23068Orientation.signs 24 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164))).map Grid.toRows)
private def box23068_15_gram43_run64 : Option (Grid 12) := box23068_15_gram43_run64Rows.map Grid.ofRows
private theorem box23068_15_gram43_run64_eq : (box23068_15_gram43_run32.bind (run row23068Orientation.signs 24 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164)) = box23068_15_gram43_run64 := by decide +kernel

private theorem box23068_15_gram43_run : box23068_15_gram41_right.bind (run row23068Orientation.signs 88 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8b7626052b732703265b1ba71b25176b061b02130321071947094a184a672b7626052b73265b18461b351b251b05191b061b06490b96074602150764084305310) = box23068_15_gram43_run64 :=
  run_from_eq row23068Orientation.signs 32 56 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8b7626052b732703265b1ba71b25176b061b02130321071947094a184a672b7626052b73265b18461b351b251b05191b061b06490b96074602150764084305310 box23068_15_gram43_run0_eq (run_from_eq row23068Orientation.signs 32 24 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8 box23068_15_gram43_run32_eq (box23068_15_gram43_run64_eq))

def box23068_15_gram43 : Tree 12 := .close 88 0x61a4a672a132a6b1ba81a231ba2161b06490a3b8a164a273605265b1a681ba71a67161b0649021303210a3b87194a164b76260527132a6b186b165b1ba81ba71b25161b064907460213032107194a164a683b762635260527132703286b165b1b25176b061b06490746021303210a3b8b7626052b732703265b1ba71b25176b061b02130321071947094a184a672b7626052b73265b18461b351b251b05191b061b06490b96074602150764084305310
private theorem box23068_15_gram43_checked : box23068_15_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram43_run (by decide +kernel)

def box23068_15_gram41 : Tree 12 := .split 41 0x7094605286b165b1405161b06490605265b154b161b04390b4607460605265b161b07640605265b1405161b06490605265b154b161b0b46074606052405165b254b165b0b460b310b210805385b1b251b051 0 5 (172095489149643) box23068_15_gram42 box23068_15_gram43
private theorem box23068_15_gram41_checked : box23068_15_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram41_run box23068_15_gram41_left_eq box23068_15_gram41_right_eq box23068_15_gram42_checked box23068_15_gram43_checked

private def box23068_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram40_right.bind (run row23068Orientation.signs 1 0xb310))).map Grid.toRows)
private def box23068_15_gram44_run0 : Option (Grid 12) := box23068_15_gram44_run0Rows.map Grid.ofRows
private theorem box23068_15_gram44_run0_eq : (box23068_15_gram40_right.bind (run row23068Orientation.signs 1 0xb310)) = box23068_15_gram44_run0 := by decide +kernel

private theorem box23068_15_gram44_run : box23068_15_gram40_right.bind (run row23068Orientation.signs 1 0xb310) = box23068_15_gram44_run0 :=
  box23068_15_gram44_run0_eq

private def box23068_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram44_run0 0 0 0 5 (172095489149643) false).map Grid.toRows)
private def box23068_15_gram44_left : Option (Grid 12) := box23068_15_gram44_leftRows.map Grid.ofRows
private theorem box23068_15_gram44_left_eq : splitChild? row23068Orientation.signs box23068_15_gram44_run0 0 0 0 5 (172095489149643) false = box23068_15_gram44_left := by decide +kernel

private def box23068_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram44_run0 0 0 0 5 (172095489149643) true).map Grid.toRows)
private def box23068_15_gram44_right : Option (Grid 12) := box23068_15_gram44_rightRows.map Grid.ofRows
private theorem box23068_15_gram44_right_eq : splitChild? row23068Orientation.signs box23068_15_gram44_run0 0 0 0 5 (172095489149643) true = box23068_15_gram44_right := by decide +kernel

private def box23068_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram44_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23068_15_gram45_run0 : Option (Grid 12) := box23068_15_gram45_run0Rows.map Grid.ofRows
private theorem box23068_15_gram45_run0_eq : (box23068_15_gram44_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150)) = box23068_15_gram45_run0 := by decide +kernel

private theorem box23068_15_gram45_run : box23068_15_gram44_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150) = box23068_15_gram45_run0 :=
  box23068_15_gram45_run0_eq

def box23068_15_gram45 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23068_15_gram45_checked : box23068_15_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram45_run (by decide +kernel)

private def box23068_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram44_right.bind (run row23068Orientation.signs 32 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251425140519231b46021303210753254b1405176b074b091b0b490b960b4602130321065b26052b73254b1b251b4602130321065b2b762b351b251b05121505310))).map Grid.toRows)
private def box23068_15_gram46_run0 : Option (Grid 12) := box23068_15_gram46_run0Rows.map Grid.ofRows
private theorem box23068_15_gram46_run0_eq : (box23068_15_gram44_right.bind (run row23068Orientation.signs 32 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251425140519231b46021303210753254b1405176b074b091b0b490b960b4602130321065b26052b73254b1b251b4602130321065b2b762b351b251b05121505310)) = box23068_15_gram46_run0 := by decide +kernel

private def box23068_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram46_run0.bind (run row23068Orientation.signs 32 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251))).map Grid.toRows)
private def box23068_15_gram46_run32 : Option (Grid 12) := box23068_15_gram46_run32Rows.map Grid.ofRows
private theorem box23068_15_gram46_run32_eq : (box23068_15_gram46_run0.bind (run row23068Orientation.signs 32 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251)) = box23068_15_gram46_run32 := by decide +kernel

private def box23068_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram46_run32.bind (run row23068Orientation.signs 17 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1))).map Grid.toRows)
private def box23068_15_gram46_run64 : Option (Grid 12) := box23068_15_gram46_run64Rows.map Grid.ofRows
private theorem box23068_15_gram46_run64_eq : (box23068_15_gram46_run32.bind (run row23068Orientation.signs 17 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1)) = box23068_15_gram46_run64 := by decide +kernel

private theorem box23068_15_gram46_run : box23068_15_gram44_right.bind (run row23068Orientation.signs 81 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251425140519231b46021303210753254b1405176b074b091b0b490b960b4602130321065b26052b73254b1b251b4602130321065b2b762b351b251b05121505310) = box23068_15_gram46_run64 :=
  run_from_eq row23068Orientation.signs 32 49 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251425140519231b46021303210753254b1405176b074b091b0b490b960b4602130321065b26052b73254b1b251b4602130321065b2b762b351b251b05121505310 box23068_15_gram46_run0_eq (run_from_eq row23068Orientation.signs 32 17 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251 box23068_15_gram46_run32_eq (box23068_15_gram46_run64_eq))

private def box23068_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram46_run64 0 0 1 11 (67592475469564) false).map Grid.toRows)
private def box23068_15_gram46_left : Option (Grid 12) := box23068_15_gram46_leftRows.map Grid.ofRows
private theorem box23068_15_gram46_left_eq : splitChild? row23068Orientation.signs box23068_15_gram46_run64 0 0 1 11 (67592475469564) false = box23068_15_gram46_left := by decide +kernel

private def box23068_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram46_run64 0 0 1 11 (67592475469564) true).map Grid.toRows)
private def box23068_15_gram46_right : Option (Grid 12) := box23068_15_gram46_rightRows.map Grid.ofRows
private theorem box23068_15_gram46_right_eq : splitChild? row23068Orientation.signs box23068_15_gram46_run64 0 0 1 11 (67592475469564) true = box23068_15_gram46_right := by decide +kernel

private def box23068_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram46_left.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1a2b1ba81ba2161b06490a3b8a164a273605265b1a681ba71a67161b06490a3b8a1646052a6b186b165b1ba7161b06490b310a683b7626352605286b165b1b251b05161b0))).map Grid.toRows)
private def box23068_15_gram47_run0 : Option (Grid 12) := box23068_15_gram47_run0Rows.map Grid.ofRows
private theorem box23068_15_gram47_run0_eq : (box23068_15_gram46_left.bind (run row23068Orientation.signs 32 0x61a4a672a132a6b1a2b1ba81ba2161b06490a3b8a164a273605265b1a681ba71a67161b06490a3b8a1646052a6b186b165b1ba7161b06490b310a683b7626352605286b165b1b251b05161b0)) = box23068_15_gram47_run0 := by decide +kernel

private def box23068_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram47_run0.bind (run row23068Orientation.signs 6 0x61a4a672a132a6b1a2b1ba81))).map Grid.toRows)
private def box23068_15_gram47_run32 : Option (Grid 12) := box23068_15_gram47_run32Rows.map Grid.ofRows
private theorem box23068_15_gram47_run32_eq : (box23068_15_gram47_run0.bind (run row23068Orientation.signs 6 0x61a4a672a132a6b1a2b1ba81)) = box23068_15_gram47_run32 := by decide +kernel

private theorem box23068_15_gram47_run : box23068_15_gram46_left.bind (run row23068Orientation.signs 38 0x61a4a672a132a6b1a2b1ba81ba2161b06490a3b8a164a273605265b1a681ba71a67161b06490a3b8a1646052a6b186b165b1ba7161b06490b310a683b7626352605286b165b1b251b05161b0) = box23068_15_gram47_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x61a4a672a132a6b1a2b1ba81ba2161b06490a3b8a164a273605265b1a681ba71a67161b06490a3b8a1646052a6b186b165b1ba7161b06490b310a683b7626352605286b165b1b251b05161b0 box23068_15_gram47_run0_eq (box23068_15_gram47_run32_eq)

def box23068_15_gram47 : Tree 12 := .close 38 0x61a4a672a132a6b1a2b1ba81ba2161b06490a3b8a164a273605265b1a681ba71a67161b06490a3b8a1646052a6b186b165b1ba7161b06490b310a683b7626352605286b165b1b251b05161b0
private theorem box23068_15_gram47_checked : box23068_15_gram47.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram47_run (by decide +kernel)

private def box23068_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram46_right.bind (run row23068Orientation.signs 32 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a16482536052b732a6b186b185b1ba7161b064907450b310a1b471947094a68365b263526052b732743286b165b154b142b1ba71b351b251b0514051432161b04390b460))).map Grid.toRows)
private def box23068_15_gram48_run0 : Option (Grid 12) := box23068_15_gram48_run0Rows.map Grid.ofRows
private theorem box23068_15_gram48_run0_eq : (box23068_15_gram46_right.bind (run row23068Orientation.signs 32 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a16482536052b732a6b186b185b1ba7161b064907450b310a1b471947094a68365b263526052b732743286b165b154b142b1ba71b351b251b0514051432161b04390b460)) = box23068_15_gram48_run0 := by decide +kernel

private def box23068_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram48_run0.bind (run row23068Orientation.signs 26 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a1648253))).map Grid.toRows)
private def box23068_15_gram48_run32 : Option (Grid 12) := box23068_15_gram48_run32Rows.map Grid.ofRows
private theorem box23068_15_gram48_run32_eq : (box23068_15_gram48_run0.bind (run row23068Orientation.signs 26 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a1648253)) = box23068_15_gram48_run32 := by decide +kernel

private theorem box23068_15_gram48_run : box23068_15_gram46_right.bind (run row23068Orientation.signs 58 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a16482536052b732a6b186b185b1ba7161b064907450b310a1b471947094a68365b263526052b732743286b165b154b142b1ba71b351b251b0514051432161b04390b460) = box23068_15_gram48_run32 :=
  run_from_eq row23068Orientation.signs 32 26 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a16482536052b732a6b186b185b1ba7161b064907450b310a1b471947094a68365b263526052b732743286b165b154b142b1ba71b351b251b0514051432161b04390b460 box23068_15_gram48_run0_eq (box23068_15_gram48_run32_eq)

def box23068_15_gram48 : Tree 12 := .close 58 0xa231a3b8a164a273a681ba21a62161b06490a3b8a164a2736052813286b165b1ba81a681ba71a67161b06490a3b87194a16482536052b732a6b186b185b1ba7161b064907450b310a1b471947094a68365b263526052b732743286b165b154b142b1ba71b351b251b0514051432161b04390b460
private theorem box23068_15_gram48_checked : box23068_15_gram48.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram48_run (by decide +kernel)

def box23068_15_gram46 : Tree 12 := .split 81 0xa3b84297a1b47194743254b1ba714251405143214390b4604297a1b47194743254b1ba71425140519231432191b064904390b960b4604297a1b471946052743254b140519231432191b06490b960b4603210429765b2b76260527132703254b1b251425140519231b46021303210753254b1405176b074b091b0b490b960b4602130321065b26052b73254b1b251b4602130321065b2b762b351b251b05121505310 1 11 (67592475469564) box23068_15_gram47 box23068_15_gram48
private theorem box23068_15_gram46_checked : box23068_15_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram46_run box23068_15_gram46_left_eq box23068_15_gram46_right_eq box23068_15_gram47_checked box23068_15_gram48_checked

def box23068_15_gram44 : Tree 12 := .split 1 0xb310 0 5 (172095489149643) box23068_15_gram45 box23068_15_gram46
private theorem box23068_15_gram44_checked : box23068_15_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram44_run box23068_15_gram44_left_eq box23068_15_gram44_right_eq box23068_15_gram45_checked box23068_15_gram46_checked

def box23068_15_gram40 : Tree 12 := .split 10 0x71327032213032102130321080b1b05121505310 1 11 (64163738786295) box23068_15_gram41 box23068_15_gram44
theorem box23068_15_gram40_checked : box23068_15_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram40_run box23068_15_gram40_left_eq box23068_15_gram40_right_eq box23068_15_gram41_checked box23068_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

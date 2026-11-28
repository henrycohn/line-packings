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
private def box23068_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram60_left.bind (run row23068Orientation.signs 16 0x75327132703232102130321021303210605265b02130321061b5b05121505310))).map Grid.toRows)
private def box23068_15_gram61_run0 : Option (Grid 12) := box23068_15_gram61_run0Rows.map Grid.ofRows
private theorem box23068_15_gram61_run0_eq : (box23068_15_gram60_left.bind (run row23068Orientation.signs 16 0x75327132703232102130321021303210605265b02130321061b5b05121505310)) = box23068_15_gram61_run0 := by decide +kernel

private theorem box23068_15_gram61_run : box23068_15_gram60_left.bind (run row23068Orientation.signs 16 0x75327132703232102130321021303210605265b02130321061b5b05121505310) = box23068_15_gram61_run0 :=
  box23068_15_gram61_run0_eq

private def box23068_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram61_run0 0 0 1 11 (77878685519373) false).map Grid.toRows)
private def box23068_15_gram61_left : Option (Grid 12) := box23068_15_gram61_leftRows.map Grid.ofRows
private theorem box23068_15_gram61_left_eq : splitChild? row23068Orientation.signs box23068_15_gram61_run0 0 0 1 11 (77878685519373) false = box23068_15_gram61_left := by decide +kernel

private def box23068_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram61_run0 0 0 1 11 (77878685519373) true).map Grid.toRows)
private def box23068_15_gram61_right : Option (Grid 12) := box23068_15_gram61_rightRows.map Grid.ofRows
private theorem box23068_15_gram61_right_eq : splitChild? row23068Orientation.signs box23068_15_gram61_run0 0 0 1 11 (77878685519373) true = box23068_15_gram61_right := by decide +kernel

private def box23068_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram61_left.bind (run row23068Orientation.signs 8 0x70944051745054b1b460405154b1b460))).map Grid.toRows)
private def box23068_15_gram62_run0 : Option (Grid 12) := box23068_15_gram62_run0Rows.map Grid.ofRows
private theorem box23068_15_gram62_run0_eq : (box23068_15_gram61_left.bind (run row23068Orientation.signs 8 0x70944051745054b1b460405154b1b460)) = box23068_15_gram62_run0 := by decide +kernel

private theorem box23068_15_gram62_run : box23068_15_gram61_left.bind (run row23068Orientation.signs 8 0x70944051745054b1b460405154b1b460) = box23068_15_gram62_run0 :=
  box23068_15_gram62_run0_eq

private def box23068_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram62_run0 0 0 0 5 (172095489149643) false).map Grid.toRows)
private def box23068_15_gram62_left : Option (Grid 12) := box23068_15_gram62_leftRows.map Grid.ofRows
private theorem box23068_15_gram62_left_eq : splitChild? row23068Orientation.signs box23068_15_gram62_run0 0 0 0 5 (172095489149643) false = box23068_15_gram62_left := by decide +kernel

private def box23068_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram62_run0 0 0 0 5 (172095489149643) true).map Grid.toRows)
private def box23068_15_gram62_right : Option (Grid 12) := box23068_15_gram62_rightRows.map Grid.ofRows
private theorem box23068_15_gram62_right_eq : splitChild? row23068Orientation.signs box23068_15_gram62_run0 0 0 0 5 (172095489149643) true = box23068_15_gram62_right := by decide +kernel

private def box23068_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram62_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23068_15_gram63_run0 : Option (Grid 12) := box23068_15_gram63_run0Rows.map Grid.ofRows
private theorem box23068_15_gram63_run0_eq : (box23068_15_gram62_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150)) = box23068_15_gram63_run0 := by decide +kernel

private theorem box23068_15_gram63_run : box23068_15_gram62_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150) = box23068_15_gram63_run0 :=
  box23068_15_gram63_run0_eq

def box23068_15_gram63 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23068_15_gram63_checked : box23068_15_gram63.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram63_run (by decide +kernel)

private def box23068_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram62_right.bind (run row23068Orientation.signs 32 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b49074502130321071947094a184b73275327132703284b154b1b2514051923191b061b0b490b960b460745084302130321070948053753254b1b3514351b051b321b460745021505310))).map Grid.toRows)
private def box23068_15_gram64_run0 : Option (Grid 12) := box23068_15_gram64_run0Rows.map Grid.ofRows
private theorem box23068_15_gram64_run0_eq : (box23068_15_gram62_right.bind (run row23068Orientation.signs 32 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b49074502130321071947094a184b73275327132703284b154b1b2514051923191b061b0b490b960b460745084302130321070948053753254b1b3514351b051b321b460745021505310)) = box23068_15_gram64_run0 := by decide +kernel

private def box23068_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram64_run0.bind (run row23068Orientation.signs 32 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b4907450213032107194))).map Grid.toRows)
private def box23068_15_gram64_run32 : Option (Grid 12) := box23068_15_gram64_run32Rows.map Grid.ofRows
private theorem box23068_15_gram64_run32_eq : (box23068_15_gram64_run0.bind (run row23068Orientation.signs 32 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b4907450213032107194)) = box23068_15_gram64_run32 := by decide +kernel

private def box23068_15_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram64_run32.bind (run row23068Orientation.signs 29 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32))).map Grid.toRows)
private def box23068_15_gram64_run64 : Option (Grid 12) := box23068_15_gram64_run64Rows.map Grid.ofRows
private theorem box23068_15_gram64_run64_eq : (box23068_15_gram64_run32.bind (run row23068Orientation.signs 29 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32)) = box23068_15_gram64_run64 := by decide +kernel

private theorem box23068_15_gram64_run : box23068_15_gram62_right.bind (run row23068Orientation.signs 93 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b49074502130321071947094a184b73275327132703284b154b1b2514051923191b061b0b490b960b460745084302130321070948053753254b1b3514351b051b321b460745021505310) = box23068_15_gram64_run64 :=
  run_from_eq row23068Orientation.signs 32 61 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b49074502130321071947094a184b73275327132703284b154b1b2514051923191b061b0b490b960b460745084302130321070948053753254b1b3514351b051b321b460745021505310 box23068_15_gram64_run0_eq (run_from_eq row23068Orientation.signs 32 29 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b4907450213032107194 box23068_15_gram64_run32_eq (box23068_15_gram64_run64_eq))

private def box23068_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram64_run64 0 0 1 11 (74449948836103) false).map Grid.toRows)
private def box23068_15_gram64_left : Option (Grid 12) := box23068_15_gram64_leftRows.map Grid.ofRows
private theorem box23068_15_gram64_left_eq : splitChild? row23068Orientation.signs box23068_15_gram64_run64 0 0 1 11 (74449948836103) false = box23068_15_gram64_left := by decide +kernel

private def box23068_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram64_run64 0 0 1 11 (74449948836103) true).map Grid.toRows)
private def box23068_15_gram64_right : Option (Grid 12) := box23068_15_gram64_rightRows.map Grid.ofRows
private theorem box23068_15_gram64_right_eq : splitChild? row23068Orientation.signs box23068_15_gram64_run64 0 0 1 11 (74449948836103) true = box23068_15_gram64_right := by decide +kernel

private def box23068_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram64_left.bind (run row23068Orientation.signs 32 0x71a4a164a1737132a6b1ba71b721732161b06490a3b871a4a1646052ba32b732a132a6b161b0b310a3b8a164a27365b261b26052ba32a132a6b165b1b351b251b05161b0))).map Grid.toRows)
private def box23068_15_gram65_run0 : Option (Grid 12) := box23068_15_gram65_run0Rows.map Grid.ofRows
private theorem box23068_15_gram65_run0_eq : (box23068_15_gram64_left.bind (run row23068Orientation.signs 32 0x71a4a164a1737132a6b1ba71b721732161b06490a3b871a4a1646052ba32b732a132a6b161b0b310a3b8a164a27365b261b26052ba32a132a6b165b1b351b251b05161b0)) = box23068_15_gram65_run0 := by decide +kernel

private def box23068_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram65_run0.bind (run row23068Orientation.signs 2 0x71a4a164))).map Grid.toRows)
private def box23068_15_gram65_run32 : Option (Grid 12) := box23068_15_gram65_run32Rows.map Grid.ofRows
private theorem box23068_15_gram65_run32_eq : (box23068_15_gram65_run0.bind (run row23068Orientation.signs 2 0x71a4a164)) = box23068_15_gram65_run32 := by decide +kernel

private theorem box23068_15_gram65_run : box23068_15_gram64_left.bind (run row23068Orientation.signs 34 0x71a4a164a1737132a6b1ba71b721732161b06490a3b871a4a1646052ba32b732a132a6b161b0b310a3b8a164a27365b261b26052ba32a132a6b165b1b351b251b05161b0) = box23068_15_gram65_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x71a4a164a1737132a6b1ba71b721732161b06490a3b871a4a1646052ba32b732a132a6b161b0b310a3b8a164a27365b261b26052ba32a132a6b165b1b351b251b05161b0 box23068_15_gram65_run0_eq (box23068_15_gram65_run32_eq)

def box23068_15_gram65 : Tree 12 := .close 34 0x71a4a164a1737132a6b1ba71b721732161b06490a3b871a4a1646052ba32b732a132a6b161b0b310a3b8a164a27365b261b26052ba32a132a6b165b1b351b251b05161b0
private theorem box23068_15_gram65_checked : box23068_15_gram65.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram65_run (by decide +kernel)

private def box23068_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram64_right.bind (run row23068Orientation.signs 30 0x732171a4a174a132713274b1b7217321b460a3b871a4a164a2736052ba32b732a132a6b161b0b310a3b8a164a27365b2ba32a132a6b1b351b251b051))).map Grid.toRows)
private def box23068_15_gram66_run0 : Option (Grid 12) := box23068_15_gram66_run0Rows.map Grid.ofRows
private theorem box23068_15_gram66_run0_eq : (box23068_15_gram64_right.bind (run row23068Orientation.signs 30 0x732171a4a174a132713274b1b7217321b460a3b871a4a164a2736052ba32b732a132a6b161b0b310a3b8a164a27365b2ba32a132a6b1b351b251b051)) = box23068_15_gram66_run0 := by decide +kernel

private theorem box23068_15_gram66_run : box23068_15_gram64_right.bind (run row23068Orientation.signs 30 0x732171a4a174a132713274b1b7217321b460a3b871a4a164a2736052ba32b732a132a6b161b0b310a3b8a164a27365b2ba32a132a6b1b351b251b051) = box23068_15_gram66_run0 :=
  box23068_15_gram66_run0_eq

def box23068_15_gram66 : Tree 12 := .close 30 0x732171a4a174a132713274b1b7217321b460a3b871a4a164a2736052ba32b732a132a6b161b0b310a3b8a164a27365b2ba32a132a6b1b351b251b051
private theorem box23068_15_gram66_checked : box23068_15_gram66.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram66_run (by decide +kernel)

def box23068_15_gram64 : Tree 12 := .split 93 0xa3b8a184a27384a2ba32a1328132a3b8a273ba32a3b8a273ba32a6b8a3b8a273ba32a3b8a2738253ba32a3b8a273ba3221303210a3b8a273ba32a3b8a27386b185b1ba71a3b8a1b47194b73242b1ba71b251b4607450213032104297a1b471947094b732753271327032ba71b2514051b49074502130321071947094a184b73275327132703284b154b1b2514051923191b061b0b490b960b460745084302130321070948053753254b1b3514351b051b321b460745021505310 1 11 (74449948836103) box23068_15_gram65 box23068_15_gram66
private theorem box23068_15_gram64_checked : box23068_15_gram64.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram64_run box23068_15_gram64_left_eq box23068_15_gram64_right_eq box23068_15_gram65_checked box23068_15_gram66_checked

def box23068_15_gram62 : Tree 12 := .split 8 0x70944051745054b1b460405154b1b460 0 5 (172095489149643) box23068_15_gram63 box23068_15_gram64
private theorem box23068_15_gram62_checked : box23068_15_gram62.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram62_run box23068_15_gram62_left_eq box23068_15_gram62_right_eq box23068_15_gram63_checked box23068_15_gram64_checked

private def box23068_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram61_right.bind (run row23068Orientation.signs 32 0x709454b143514051b46054b14051b46074b154b14051b460719474b154b14051b4607194b73254b1405191b0b960b4607450b310b210805385b154b1b251b051b460))).map Grid.toRows)
private def box23068_15_gram67_run0 : Option (Grid 12) := box23068_15_gram67_run0Rows.map Grid.ofRows
private theorem box23068_15_gram67_run0_eq : (box23068_15_gram61_right.bind (run row23068Orientation.signs 32 0x709454b143514051b46054b14051b46074b154b14051b460719474b154b14051b4607194b73254b1405191b0b960b4607450b310b210805385b154b1b251b051b460)) = box23068_15_gram67_run0 := by decide +kernel

private def box23068_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram67_run0.bind (run row23068Orientation.signs 1 0x7094))).map Grid.toRows)
private def box23068_15_gram67_run32 : Option (Grid 12) := box23068_15_gram67_run32Rows.map Grid.ofRows
private theorem box23068_15_gram67_run32_eq : (box23068_15_gram67_run0.bind (run row23068Orientation.signs 1 0x7094)) = box23068_15_gram67_run32 := by decide +kernel

private theorem box23068_15_gram67_run : box23068_15_gram61_right.bind (run row23068Orientation.signs 33 0x709454b143514051b46054b14051b46074b154b14051b460719474b154b14051b4607194b73254b1405191b0b960b4607450b310b210805385b154b1b251b051b460) = box23068_15_gram67_run32 :=
  run_from_eq row23068Orientation.signs 32 1 0x709454b143514051b46054b14051b46074b154b14051b460719474b154b14051b4607194b73254b1405191b0b960b4607450b310b210805385b154b1b251b051b460 box23068_15_gram67_run0_eq (box23068_15_gram67_run32_eq)

private def box23068_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram67_run32 0 0 0 5 (172095489149643) false).map Grid.toRows)
private def box23068_15_gram67_left : Option (Grid 12) := box23068_15_gram67_leftRows.map Grid.ofRows
private theorem box23068_15_gram67_left_eq : splitChild? row23068Orientation.signs box23068_15_gram67_run32 0 0 0 5 (172095489149643) false = box23068_15_gram67_left := by decide +kernel

private def box23068_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram67_run32 0 0 0 5 (172095489149643) true).map Grid.toRows)
private def box23068_15_gram67_right : Option (Grid 12) := box23068_15_gram67_rightRows.map Grid.ofRows
private theorem box23068_15_gram67_right_eq : splitChild? row23068Orientation.signs box23068_15_gram67_run32 0 0 0 5 (172095489149643) true = box23068_15_gram67_right := by decide +kernel

private def box23068_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram67_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23068_15_gram68_run0 : Option (Grid 12) := box23068_15_gram68_run0Rows.map Grid.ofRows
private theorem box23068_15_gram68_run0_eq : (box23068_15_gram67_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150)) = box23068_15_gram68_run0 := by decide +kernel

private theorem box23068_15_gram68_run : box23068_15_gram67_left.bind (run row23068Orientation.signs 7 0x3251532032512130532032102150) = box23068_15_gram68_run0 :=
  box23068_15_gram68_run0_eq

def box23068_15_gram68 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23068_15_gram68_checked : box23068_15_gram68.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram68_run (by decide +kernel)

private def box23068_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram67_right.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba7121303210a3b87194a184b73281327132ba71b25191b0b490b960745084302130321071947094a18482538053b7327532b3514351b251b05140517450215084305310))).map Grid.toRows)
private def box23068_15_gram69_run0 : Option (Grid 12) := box23068_15_gram69_run0Rows.map Grid.ofRows
private theorem box23068_15_gram69_run0_eq : (box23068_15_gram67_right.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba7121303210a3b87194a184b73281327132ba71b25191b0b490b960745084302130321071947094a18482538053b7327532b3514351b251b05140517450215084305310)) = box23068_15_gram69_run0 := by decide +kernel

private def box23068_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba712130))).map Grid.toRows)
private def box23068_15_gram69_run32 : Option (Grid 12) := box23068_15_gram69_run32Rows.map Grid.ofRows
private theorem box23068_15_gram69_run32_eq : (box23068_15_gram69_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba712130)) = box23068_15_gram69_run32 := by decide +kernel

private def box23068_15_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_run32.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba328132))).map Grid.toRows)
private def box23068_15_gram69_run64 : Option (Grid 12) := box23068_15_gram69_run64Rows.map Grid.ofRows
private theorem box23068_15_gram69_run64_eq : (box23068_15_gram69_run32.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba328132)) = box23068_15_gram69_run64 := by decide +kernel

private def box23068_15_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_run64.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2))).map Grid.toRows)
private def box23068_15_gram69_run96 : Option (Grid 12) := box23068_15_gram69_run96Rows.map Grid.ofRows
private theorem box23068_15_gram69_run96_eq : (box23068_15_gram69_run64.bind (run row23068Orientation.signs 32 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2)) = box23068_15_gram69_run96 := by decide +kernel

private def box23068_15_gram69_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_run96.bind (run row23068Orientation.signs 17 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b84297))).map Grid.toRows)
private def box23068_15_gram69_run128 : Option (Grid 12) := box23068_15_gram69_run128Rows.map Grid.ofRows
private theorem box23068_15_gram69_run128_eq : (box23068_15_gram69_run96.bind (run row23068Orientation.signs 17 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b84297)) = box23068_15_gram69_run128 := by decide +kernel

private theorem box23068_15_gram69_run : box23068_15_gram67_right.bind (run row23068Orientation.signs 145 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba7121303210a3b87194a184b73281327132ba71b25191b0b490b960745084302130321071947094a18482538053b7327532b3514351b251b05140517450215084305310) = box23068_15_gram69_run128 :=
  run_from_eq row23068Orientation.signs 32 113 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba7121303210a3b87194a184b73281327132ba71b25191b0b490b960745084302130321071947094a18482538053b7327532b3514351b251b05140517450215084305310 box23068_15_gram69_run0_eq (run_from_eq row23068Orientation.signs 32 81 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba712130 box23068_15_gram69_run32_eq (run_from_eq row23068Orientation.signs 32 49 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba328132 box23068_15_gram69_run64_eq (run_from_eq row23068Orientation.signs 32 17 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2 box23068_15_gram69_run96_eq (box23068_15_gram69_run128_eq))))

private def box23068_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram69_run128 0 0 1 11 (81307422202642) false).map Grid.toRows)
private def box23068_15_gram69_left : Option (Grid 12) := box23068_15_gram69_leftRows.map Grid.ofRows
private theorem box23068_15_gram69_left_eq : splitChild? row23068Orientation.signs box23068_15_gram69_run128 0 0 1 11 (81307422202642) false = box23068_15_gram69_left := by decide +kernel

private def box23068_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram69_run128 0 0 1 11 (81307422202642) true).map Grid.toRows)
private def box23068_15_gram69_right : Option (Grid 12) := box23068_15_gram69_rightRows.map Grid.ofRows
private theorem box23068_15_gram69_right_eq : splitChild? row23068Orientation.signs box23068_15_gram69_run128 0 0 1 11 (81307422202642) true = box23068_15_gram69_right := by decide +kernel

private def box23068_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_left.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321))).map Grid.toRows)
private def box23068_15_gram70_run0 : Option (Grid 12) := box23068_15_gram70_run0Rows.map Grid.ofRows
private theorem box23068_15_gram70_run0_eq : (box23068_15_gram69_left.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321)) = box23068_15_gram70_run0 := by decide +kernel

private theorem box23068_15_gram70_run : box23068_15_gram69_left.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321) = box23068_15_gram70_run0 :=
  box23068_15_gram70_run0_eq

def box23068_15_gram70 : Tree 12 := .close 8 0x42a3a273427343a2a342437142317321
private theorem box23068_15_gram70_checked : box23068_15_gram70.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram70_run (by decide +kernel)

private def box23068_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram69_right.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321))).map Grid.toRows)
private def box23068_15_gram71_run0 : Option (Grid 12) := box23068_15_gram71_run0Rows.map Grid.ofRows
private theorem box23068_15_gram71_run0_eq : (box23068_15_gram69_right.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321)) = box23068_15_gram71_run0 := by decide +kernel

private theorem box23068_15_gram71_run : box23068_15_gram69_right.bind (run row23068Orientation.signs 8 0x42a3a273427343a2a342437142317321) = box23068_15_gram71_run0 :=
  box23068_15_gram71_run0_eq

def box23068_15_gram71 : Tree 12 := .close 8 0x42a3a273427343a2a342437142317321
private theorem box23068_15_gram71_checked : box23068_15_gram71.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram71_run (by decide +kernel)

def box23068_15_gram69 : Tree 12 := .split 145 0xa3b871a4a184a273427384a243a2ba32a1328132713274b1b75173214321a3b8429771a4a184a273825384a2ba327532a132713285b174b1b7517321a3b8429771a4a184a27384a2ba32a132813274b1b7513210a3b8429771a4a184a273825384a2ba32b7327532a132713285b1745021303210a3b842977094a273ba328132a3b8a2738253ba3285b142b1b25140519231745021303210a3b87094a273ba32813254b1b490745021303210a3b842977094a2738253ba32703285b1b25121303210a3b8a273ba3275328132b251405121303210a3b8a273825385b154b1ba7121303210a3b87194a184b73281327132ba71b25191b0b490b960745084302130321071947094a18482538053b7327532b3514351b251b05140517450215084305310 1 11 (81307422202642) box23068_15_gram70 box23068_15_gram71
private theorem box23068_15_gram69_checked : box23068_15_gram69.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram69_run box23068_15_gram69_left_eq box23068_15_gram69_right_eq box23068_15_gram70_checked box23068_15_gram71_checked

def box23068_15_gram67 : Tree 12 := .split 33 0x709454b143514051b46054b14051b46074b154b14051b460719474b154b14051b4607194b73254b1405191b0b960b4607450b310b210805385b154b1b251b051b460 0 5 (172095489149643) box23068_15_gram68 box23068_15_gram69
private theorem box23068_15_gram67_checked : box23068_15_gram67.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram67_run box23068_15_gram67_left_eq box23068_15_gram67_right_eq box23068_15_gram68_checked box23068_15_gram69_checked

def box23068_15_gram61 : Tree 12 := .split 16 0x75327132703232102130321021303210605265b02130321061b5b05121505310 1 11 (77878685519373) box23068_15_gram62 box23068_15_gram67
theorem box23068_15_gram61_checked : box23068_15_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram61_run box23068_15_gram61_left_eq box23068_15_gram61_right_eq box23068_15_gram62_checked box23068_15_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

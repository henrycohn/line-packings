module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram48_right.bind (run row23068Orientation.signs 6 0x61b56052753265b032505310))).map Grid.toRows)
private def box23068_14_gram56_run0 : Option (Grid 12) := box23068_14_gram56_run0Rows.map Grid.ofRows
private theorem box23068_14_gram56_run0_eq : (box23068_14_gram48_right.bind (run row23068Orientation.signs 6 0x61b56052753265b032505310)) = box23068_14_gram56_run0 := by decide +kernel

private theorem box23068_14_gram56_run : box23068_14_gram48_right.bind (run row23068Orientation.signs 6 0x61b56052753265b032505310) = box23068_14_gram56_run0 :=
  box23068_14_gram56_run0_eq

private def box23068_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram56_run0 0 0 1 11 (77449726656661) false).map Grid.toRows)
private def box23068_14_gram56_left : Option (Grid 12) := box23068_14_gram56_leftRows.map Grid.ofRows
private theorem box23068_14_gram56_left_eq : splitChild? row23068Orientation.signs box23068_14_gram56_run0 0 0 1 11 (77449726656661) false = box23068_14_gram56_left := by decide +kernel

private def box23068_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram56_run0 0 0 1 11 (77449726656661) true).map Grid.toRows)
private def box23068_14_gram56_right : Option (Grid 12) := box23068_14_gram56_rightRows.map Grid.ofRows
private theorem box23068_14_gram56_right_eq : splitChild? row23068Orientation.signs box23068_14_gram56_run0 0 0 1 11 (77449726656661) true = box23068_14_gram56_right := by decide +kernel

private def box23068_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram56_left.bind (run row23068Orientation.signs 4 0x43b0b460b310b051))).map Grid.toRows)
private def box23068_14_gram57_run0 : Option (Grid 12) := box23068_14_gram57_run0Rows.map Grid.ofRows
private theorem box23068_14_gram57_run0_eq : (box23068_14_gram56_left.bind (run row23068Orientation.signs 4 0x43b0b460b310b051)) = box23068_14_gram57_run0 := by decide +kernel

private theorem box23068_14_gram57_run : box23068_14_gram56_left.bind (run row23068Orientation.signs 4 0x43b0b460b310b051) = box23068_14_gram57_run0 :=
  box23068_14_gram57_run0_eq

private def box23068_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram57_run0 0 0 0 5 (182474960777063) false).map Grid.toRows)
private def box23068_14_gram57_left : Option (Grid 12) := box23068_14_gram57_leftRows.map Grid.ofRows
private theorem box23068_14_gram57_left_eq : splitChild? row23068Orientation.signs box23068_14_gram57_run0 0 0 0 5 (182474960777063) false = box23068_14_gram57_left := by decide +kernel

private def box23068_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram57_run0 0 0 0 5 (182474960777063) true).map Grid.toRows)
private def box23068_14_gram57_right : Option (Grid 12) := box23068_14_gram57_rightRows.map Grid.ofRows
private theorem box23068_14_gram57_right_eq : splitChild? row23068Orientation.signs box23068_14_gram57_run0 0 0 0 5 (182474960777063) true = box23068_14_gram57_right := by decide +kernel

private def box23068_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram57_left.bind (run row23068Orientation.signs 32 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71b4904390b4607450a1b47194709440517450709454b14051b4907450b73275327132703254b1405191b0b490b960b4603210605254b1b351b251b05121505310))).map Grid.toRows)
private def box23068_14_gram58_run0 : Option (Grid 12) := box23068_14_gram58_run0Rows.map Grid.ofRows
private theorem box23068_14_gram58_run0_eq : (box23068_14_gram57_left.bind (run row23068Orientation.signs 32 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71b4904390b4607450a1b47194709440517450709454b14051b4907450b73275327132703254b1405191b0b490b960b4603210605254b1b351b251b05121505310)) = box23068_14_gram58_run0 := by decide +kernel

private def box23068_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram58_run0.bind (run row23068Orientation.signs 18 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71))).map Grid.toRows)
private def box23068_14_gram58_run32 : Option (Grid 12) := box23068_14_gram58_run32Rows.map Grid.ofRows
private theorem box23068_14_gram58_run32_eq : (box23068_14_gram58_run0.bind (run row23068Orientation.signs 18 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71)) = box23068_14_gram58_run32 := by decide +kernel

private theorem box23068_14_gram58_run : box23068_14_gram57_left.bind (run row23068Orientation.signs 50 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71b4904390b4607450a1b47194709440517450709454b14051b4907450b73275327132703254b1405191b0b490b960b4603210605254b1b351b251b05121505310) = box23068_14_gram58_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71b4904390b4607450a1b47194709440517450709454b14051b4907450b73275327132703254b1405191b0b490b960b4603210605254b1b351b251b05121505310 box23068_14_gram58_run0_eq (box23068_14_gram58_run32_eq)

private def box23068_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram58_run32 0 0 1 11 (73973200628236) false).map Grid.toRows)
private def box23068_14_gram58_left : Option (Grid 12) := box23068_14_gram58_leftRows.map Grid.ofRows
private theorem box23068_14_gram58_left_eq : splitChild? row23068Orientation.signs box23068_14_gram58_run32 0 0 1 11 (73973200628236) false = box23068_14_gram58_left := by decide +kernel

private def box23068_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram58_run32 0 0 1 11 (73973200628236) true).map Grid.toRows)
private def box23068_14_gram58_right : Option (Grid 12) := box23068_14_gram58_rightRows.map Grid.ofRows
private theorem box23068_14_gram58_right_eq : splitChild? row23068Orientation.signs box23068_14_gram58_run32 0 0 1 11 (73973200628236) true = box23068_14_gram58_right := by decide +kernel

private def box23068_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram58_left.bind (run row23068Orientation.signs 32 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052a6b186b165b154b1ba7161b0b4906490b960a6b8a1b471946052b73286b165b161b0b490b960b46074507640b3108253605285b165b154b1ba71b251b05161b0))).map Grid.toRows)
private def box23068_14_gram59_run0 : Option (Grid 12) := box23068_14_gram59_run0Rows.map Grid.ofRows
private theorem box23068_14_gram59_run0_eq : (box23068_14_gram58_left.bind (run row23068Orientation.signs 32 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052a6b186b165b154b1ba7161b0b4906490b960a6b8a1b471946052b73286b165b161b0b490b960b46074507640b3108253605285b165b154b1ba71b251b05161b0)) = box23068_14_gram59_run0 := by decide +kernel

private def box23068_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram59_run0.bind (run row23068Orientation.signs 24 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052))).map Grid.toRows)
private def box23068_14_gram59_run32 : Option (Grid 12) := box23068_14_gram59_run32Rows.map Grid.ofRows
private theorem box23068_14_gram59_run32_eq : (box23068_14_gram59_run0.bind (run row23068Orientation.signs 24 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052)) = box23068_14_gram59_run32 := by decide +kernel

private theorem box23068_14_gram59_run : box23068_14_gram58_left.bind (run row23068Orientation.signs 56 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052a6b186b165b154b1ba7161b0b4906490b960a6b8a1b471946052b73286b165b161b0b490b960b46074507640b3108253605285b165b154b1ba71b251b05161b0) = box23068_14_gram59_run32 :=
  run_from_eq row23068Orientation.signs 32 24 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052a6b186b165b154b1ba7161b0b4906490b960a6b8a1b471946052b73286b165b161b0b490b960b46074507640b3108253605285b165b154b1ba71b251b05161b0 box23068_14_gram59_run0_eq (box23068_14_gram59_run32_eq)

def box23068_14_gram59 : Tree 12 := .close 56 0x3297928787a573a5a532a5b1ba81a581a3b8a16498b3a273a681ba71a671923191b061b06490a3b87194a16474536052a6b186b165b154b1ba7161b0b4906490b960a6b8a1b471946052b73286b165b161b0b490b960b46074507640b3108253605285b165b154b1ba71b251b05161b0
private theorem box23068_14_gram59_checked : box23068_14_gram59.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram59_run (by decide +kernel)

private def box23068_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram58_right.bind (run row23068Orientation.signs 32 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0b960a3b8a2736052ba3265b161b0a3b8a273605265b1ba71953161b0b310a6b8a3b8a1b4719474536052b73286b185b165b154b1ba71b751b351b251b05161b0))).map Grid.toRows)
private def box23068_14_gram60_run0 : Option (Grid 12) := box23068_14_gram60_run0Rows.map Grid.ofRows
private theorem box23068_14_gram60_run0_eq : (box23068_14_gram58_right.bind (run row23068Orientation.signs 32 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0b960a3b8a2736052ba3265b161b0a3b8a273605265b1ba71953161b0b310a6b8a3b8a1b4719474536052b73286b185b165b154b1ba71b751b351b251b05161b0)) = box23068_14_gram60_run0 := by decide +kernel

private def box23068_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram60_run0.bind (run row23068Orientation.signs 32 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0))).map Grid.toRows)
private def box23068_14_gram60_run32 : Option (Grid 12) := box23068_14_gram60_run32Rows.map Grid.ofRows
private theorem box23068_14_gram60_run32_eq : (box23068_14_gram60_run0.bind (run row23068Orientation.signs 32 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0)) = box23068_14_gram60_run32 := by decide +kernel

private def box23068_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram60_run32.bind (run row23068Orientation.signs 14 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1))).map Grid.toRows)
private def box23068_14_gram60_run64 : Option (Grid 12) := box23068_14_gram60_run64Rows.map Grid.ofRows
private theorem box23068_14_gram60_run64_eq : (box23068_14_gram60_run32.bind (run row23068Orientation.signs 14 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1)) = box23068_14_gram60_run64 := by decide +kernel

private theorem box23068_14_gram60_run : box23068_14_gram58_right.bind (run row23068Orientation.signs 78 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0b960a3b8a2736052ba3265b161b0a3b8a273605265b1ba71953161b0b310a6b8a3b8a1b4719474536052b73286b185b165b154b1ba71b751b351b251b05161b0) = box23068_14_gram60_run64 :=
  run_from_eq row23068Orientation.signs 32 46 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0b960a3b8a2736052ba3265b161b0a3b8a273605265b1ba71953161b0b310a6b8a3b8a1b4719474536052b73286b185b165b154b1ba71b751b351b251b05161b0 box23068_14_gram60_run0_eq (run_from_eq row23068Orientation.signs 32 14 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0 box23068_14_gram60_run32_eq (box23068_14_gram60_run64_eq))

def box23068_14_gram60 : Tree 12 := .close 78 0x71a881a7a1b587a581a471a4a164a57387537532a1327132a5b1a2b1ba81a681ba718461b751a621732161b06490a3b871a4a194a273a9536052ba32a532a132a6b186b165b191b061b0b960a9b8a3b898b3a2736052ba3265b161b0b960a3b8a2736052ba3265b161b0a3b8a273605265b1ba71953161b0b310a6b8a3b8a1b4719474536052b73286b185b165b154b1ba71b751b351b251b05161b0
private theorem box23068_14_gram60_checked : box23068_14_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram60_run (by decide +kernel)

def box23068_14_gram58 : Tree 12 := .split 50 0xa1b47194ba71b4907450a1b471947094ba714351405195417450a1b47194709454b1ba71b4904390b4607450a1b47194709440517450709454b14051b4907450b73275327132703254b1405191b0b490b960b4603210605254b1b351b251b05121505310 1 11 (73973200628236) box23068_14_gram59 box23068_14_gram60
private theorem box23068_14_gram58_checked : box23068_14_gram58.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram58_run box23068_14_gram58_left_eq box23068_14_gram58_right_eq box23068_14_gram59_checked box23068_14_gram60_checked

private def box23068_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram57_right.bind (run row23068Orientation.signs 20 0xb4604297745354b140517532713286b14351923191b061b0b960b4603210805354b1b05121505310))).map Grid.toRows)
private def box23068_14_gram61_run0 : Option (Grid 12) := box23068_14_gram61_run0Rows.map Grid.ofRows
private theorem box23068_14_gram61_run0_eq : (box23068_14_gram57_right.bind (run row23068Orientation.signs 20 0xb4604297745354b140517532713286b14351923191b061b0b960b4603210805354b1b05121505310)) = box23068_14_gram61_run0 := by decide +kernel

private theorem box23068_14_gram61_run : box23068_14_gram57_right.bind (run row23068Orientation.signs 20 0xb4604297745354b140517532713286b14351923191b061b0b960b4603210805354b1b05121505310) = box23068_14_gram61_run0 :=
  box23068_14_gram61_run0_eq

private def box23068_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram61_run0 0 0 1 11 (73973200628236) false).map Grid.toRows)
private def box23068_14_gram61_left : Option (Grid 12) := box23068_14_gram61_leftRows.map Grid.ofRows
private theorem box23068_14_gram61_left_eq : splitChild? row23068Orientation.signs box23068_14_gram61_run0 0 0 1 11 (73973200628236) false = box23068_14_gram61_left := by decide +kernel

private def box23068_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram61_run0 0 0 1 11 (73973200628236) true).map Grid.toRows)
private def box23068_14_gram61_right : Option (Grid 12) := box23068_14_gram61_rightRows.map Grid.ofRows
private theorem box23068_14_gram61_right_eq : splitChild? row23068Orientation.signs box23068_14_gram61_run0 0 0 1 11 (73973200628236) true = box23068_14_gram61_right := by decide +kernel

private def box23068_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram61_left.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1ba71b751435161b0b490b960b460a1b4719495b37453605265b154b143514051953161b0b4904390b960b460b3106052b73265b154b1b251b0514051954161b0))).map Grid.toRows)
private def box23068_14_gram62_run0 : Option (Grid 12) := box23068_14_gram62_run0Rows.map Grid.ofRows
private theorem box23068_14_gram62_run0_eq : (box23068_14_gram61_left.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1ba71b751435161b0b490b960b460a1b4719495b37453605265b154b143514051953161b0b4904390b960b460b3106052b73265b154b1b251b0514051954161b0)) = box23068_14_gram62_run0 := by decide +kernel

private def box23068_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram62_run0.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1))).map Grid.toRows)
private def box23068_14_gram62_run32 : Option (Grid 12) := box23068_14_gram62_run32Rows.map Grid.ofRows
private theorem box23068_14_gram62_run32_eq : (box23068_14_gram62_run0.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1)) = box23068_14_gram62_run32 := by decide +kernel

private def box23068_14_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram62_run32.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640))).map Grid.toRows)
private def box23068_14_gram62_run64 : Option (Grid 12) := box23068_14_gram62_run64Rows.map Grid.ofRows
private theorem box23068_14_gram62_run64_eq : (box23068_14_gram62_run32.bind (run row23068Orientation.signs 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640)) = box23068_14_gram62_run64 := by decide +kernel

private theorem box23068_14_gram62_run : box23068_14_gram61_left.bind (run row23068Orientation.signs 96 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1ba71b751435161b0b490b960b460a1b4719495b37453605265b154b143514051953161b0b4904390b960b460b3106052b73265b154b1b251b0514051954161b0) = box23068_14_gram62_run64 :=
  run_from_eq row23068Orientation.signs 32 64 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1ba71b751435161b0b490b960b460a1b4719495b37453605265b154b143514051953161b0b4904390b960b460b3106052b73265b154b1b251b0514051954161b0 box23068_14_gram62_run0_eq (run_from_eq row23068Orientation.signs 32 32 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1 box23068_14_gram62_run32_eq (box23068_14_gram62_run64_eq))

def box23068_14_gram62 : Tree 12 := .close 96 0x51939573917373a2a3727532a23191b0b960a3b873957194a16490b3a27374536052753265b154b1a681ba71a6714351954191b061b064904390b960b4607640a3b8b79573957194a16490b374536052a6b186b165b154b1ba7143514051954191b061b0b49064904390b960b460a6b8b795a1b471947453605286b165b154b1ba71b751435161b0b490b960b460a1b4719495b37453605265b154b143514051953161b0b4904390b960b460b3106052b73265b154b1b251b0514051954161b0
private theorem box23068_14_gram62_checked : box23068_14_gram62.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram62_run (by decide +kernel)

private def box23068_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram61_right.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b471947453605286b165b154b1ba71b75140519231432191b061b0b4904390b960b460b31042977194a18474536052b73265b154b18461b251b0514051432161b08430))).map Grid.toRows)
private def box23068_14_gram63_run0 : Option (Grid 12) := box23068_14_gram63_run0Rows.map Grid.ofRows
private theorem box23068_14_gram63_run0_eq : (box23068_14_gram61_right.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b471947453605286b165b154b1ba71b75140519231432191b061b0b4904390b960b460b31042977194a18474536052b73265b154b18461b251b0514051432161b08430)) = box23068_14_gram63_run0 := by decide +kernel

private def box23068_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram63_run0.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b47194))).map Grid.toRows)
private def box23068_14_gram63_run32 : Option (Grid 12) := box23068_14_gram63_run32Rows.map Grid.ofRows
private theorem box23068_14_gram63_run32_eq : (box23068_14_gram63_run0.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b47194)) = box23068_14_gram63_run32 := by decide +kernel

private def box23068_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram63_run32.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b1))).map Grid.toRows)
private def box23068_14_gram63_run64 : Option (Grid 12) := box23068_14_gram63_run64Rows.map Grid.ofRows
private theorem box23068_14_gram63_run64_eq : (box23068_14_gram63_run32.bind (run row23068Orientation.signs 32 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b1)) = box23068_14_gram63_run64 := by decide +kernel

private def box23068_14_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram63_run64.bind (run row23068Orientation.signs 3 0x21a4a16442a3))).map Grid.toRows)
private def box23068_14_gram63_run96 : Option (Grid 12) := box23068_14_gram63_run96Rows.map Grid.ofRows
private theorem box23068_14_gram63_run96_eq : (box23068_14_gram63_run64.bind (run row23068Orientation.signs 3 0x21a4a16442a3)) = box23068_14_gram63_run96 := by decide +kernel

private theorem box23068_14_gram63_run : box23068_14_gram61_right.bind (run row23068Orientation.signs 99 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b471947453605286b165b154b1ba71b75140519231432191b061b0b4904390b960b460b31042977194a18474536052b73265b154b18461b251b0514051432161b08430) = box23068_14_gram63_run96 :=
  run_from_eq row23068Orientation.signs 32 67 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b471947453605286b165b154b1ba71b75140519231432191b061b0b4904390b960b460b31042977194a18474536052b73265b154b18461b251b0514051432161b08430 box23068_14_gram63_run0_eq (run_from_eq row23068Orientation.signs 32 35 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b47194 box23068_14_gram63_run32_eq (run_from_eq row23068Orientation.signs 32 3 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b1 box23068_14_gram63_run64_eq (box23068_14_gram63_run96_eq)))

def box23068_14_gram63 : Tree 12 := .close 99 0x21a4a16442a3a273a25343a2a132a5b1a2b1ba81a681ba71a371a2717321a3b871a4a164a532a132a681ba71a671b751435161b064907640a3b87194a164a27374536052a6b165b154b1ba71b7514351425161b0b4906490b960b460a3b87194a16474536052a6b165b154b1ba71b7514051432161b0b4904390b960b460a6b84297a1b471947453605286b165b154b1ba71b75140519231432191b061b0b4904390b960b460b31042977194a18474536052b73265b154b18461b251b0514051432161b08430
private theorem box23068_14_gram63_checked : box23068_14_gram63.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram63_run (by decide +kernel)

def box23068_14_gram61 : Tree 12 := .split 20 0xb4604297745354b140517532713286b14351923191b061b0b960b4603210805354b1b05121505310 1 11 (73973200628236) box23068_14_gram62 box23068_14_gram63
private theorem box23068_14_gram61_checked : box23068_14_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram61_run box23068_14_gram61_left_eq box23068_14_gram61_right_eq box23068_14_gram62_checked box23068_14_gram63_checked

def box23068_14_gram57 : Tree 12 := .split 4 0x43b0b460b310b051 0 5 (182474960777063) box23068_14_gram58 box23068_14_gram61
private theorem box23068_14_gram57_checked : box23068_14_gram57.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram57_run box23068_14_gram57_left_eq box23068_14_gram57_right_eq box23068_14_gram58_checked box23068_14_gram61_checked

private def box23068_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram56_right.bind (run row23068Orientation.signs 14 0x70944351405154b1b460405154b143b091b0b960b4607460b351b051))).map Grid.toRows)
private def box23068_14_gram64_run0 : Option (Grid 12) := box23068_14_gram64_run0Rows.map Grid.ofRows
private theorem box23068_14_gram64_run0_eq : (box23068_14_gram56_right.bind (run row23068Orientation.signs 14 0x70944351405154b1b460405154b143b091b0b960b4607460b351b051)) = box23068_14_gram64_run0 := by decide +kernel

private theorem box23068_14_gram64_run : box23068_14_gram56_right.bind (run row23068Orientation.signs 14 0x70944351405154b1b460405154b143b091b0b960b4607460b351b051) = box23068_14_gram64_run0 :=
  box23068_14_gram64_run0_eq

private def box23068_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram64_run0 0 0 0 5 (182474960777063) false).map Grid.toRows)
private def box23068_14_gram64_left : Option (Grid 12) := box23068_14_gram64_leftRows.map Grid.ofRows
private theorem box23068_14_gram64_left_eq : splitChild? row23068Orientation.signs box23068_14_gram64_run0 0 0 0 5 (182474960777063) false = box23068_14_gram64_left := by decide +kernel

private def box23068_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram64_run0 0 0 0 5 (182474960777063) true).map Grid.toRows)
private def box23068_14_gram64_right : Option (Grid 12) := box23068_14_gram64_rightRows.map Grid.ofRows
private theorem box23068_14_gram64_right_eq : splitChild? row23068Orientation.signs box23068_14_gram64_run0 0 0 0 5 (182474960777063) true = box23068_14_gram64_right := by decide +kernel

private def box23068_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram64_left.bind (run row23068Orientation.signs 32 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b73275327132703286b154b1ba71405161b0b490b960b4607450321071947094a1846052b73275327132703254b1b351b251b0514051b46074503250215084305310))).map Grid.toRows)
private def box23068_14_gram65_run0 : Option (Grid 12) := box23068_14_gram65_run0Rows.map Grid.ofRows
private theorem box23068_14_gram65_run0_eq : (box23068_14_gram64_left.bind (run row23068Orientation.signs 32 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b73275327132703286b154b1ba71405161b0b490b960b4607450321071947094a1846052b73275327132703254b1b351b251b0514051b46074503250215084305310)) = box23068_14_gram65_run0 := by decide +kernel

private def box23068_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram65_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b732))).map Grid.toRows)
private def box23068_14_gram65_run32 : Option (Grid 12) := box23068_14_gram65_run32Rows.map Grid.ofRows
private theorem box23068_14_gram65_run32_eq : (box23068_14_gram65_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b732)) = box23068_14_gram65_run32 := by decide +kernel

private def box23068_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram65_run32.bind (run row23068Orientation.signs 30 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba32))).map Grid.toRows)
private def box23068_14_gram65_run64 : Option (Grid 12) := box23068_14_gram65_run64Rows.map Grid.ofRows
private theorem box23068_14_gram65_run64_eq : (box23068_14_gram65_run32.bind (run row23068Orientation.signs 30 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba32)) = box23068_14_gram65_run64 := by decide +kernel

private theorem box23068_14_gram65_run : box23068_14_gram64_left.bind (run row23068Orientation.signs 94 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b73275327132703286b154b1ba71405161b0b490b960b4607450321071947094a1846052b73275327132703254b1b351b251b0514051b46074503250215084305310) = box23068_14_gram65_run64 :=
  run_from_eq row23068Orientation.signs 32 62 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b73275327132703286b154b1ba71405161b0b490b960b4607450321071947094a1846052b73275327132703254b1b351b251b0514051b46074503250215084305310 box23068_14_gram65_run0_eq (run_from_eq row23068Orientation.signs 32 30 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b732 box23068_14_gram65_run32_eq (box23068_14_gram65_run64_eq))

private def box23068_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram65_run64 0 0 1 11 (80926252685086) false).map Grid.toRows)
private def box23068_14_gram65_left : Option (Grid 12) := box23068_14_gram65_leftRows.map Grid.ofRows
private theorem box23068_14_gram65_left_eq : splitChild? row23068Orientation.signs box23068_14_gram65_run64 0 0 1 11 (80926252685086) false = box23068_14_gram65_left := by decide +kernel

private def box23068_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram65_run64 0 0 1 11 (80926252685086) true).map Grid.toRows)
private def box23068_14_gram65_right : Option (Grid 12) := box23068_14_gram65_rightRows.map Grid.ofRows
private theorem box23068_14_gram65_right_eq : splitChild? row23068Orientation.signs box23068_14_gram65_run64 0 0 1 11 (80926252685086) true = box23068_14_gram65_right := by decide +kernel

private def box23068_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram65_left.bind (run row23068Orientation.signs 25 0x732171a4a174a132713274b1b781b7517321b460a3b871a4a16487a3a273ba327532a1327132a6b1b351b251b051732161b0))).map Grid.toRows)
private def box23068_14_gram66_run0 : Option (Grid 12) := box23068_14_gram66_run0Rows.map Grid.ofRows
private theorem box23068_14_gram66_run0_eq : (box23068_14_gram65_left.bind (run row23068Orientation.signs 25 0x732171a4a174a132713274b1b781b7517321b460a3b871a4a16487a3a273ba327532a1327132a6b1b351b251b051732161b0)) = box23068_14_gram66_run0 := by decide +kernel

private theorem box23068_14_gram66_run : box23068_14_gram65_left.bind (run row23068Orientation.signs 25 0x732171a4a174a132713274b1b781b7517321b460a3b871a4a16487a3a273ba327532a1327132a6b1b351b251b051732161b0) = box23068_14_gram66_run0 :=
  box23068_14_gram66_run0_eq

def box23068_14_gram66 : Tree 12 := .close 25 0x732171a4a174a132713274b1b781b7517321b460a3b871a4a16487a3a273ba327532a1327132a6b1b351b251b051732161b0
private theorem box23068_14_gram66_checked : box23068_14_gram66.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram66_run (by decide +kernel)

private def box23068_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram65_right.bind (run row23068Orientation.signs 23 0x732171a4a174a132713274b1b781b7517321a3b871a4a16487a3a273ba327532a1327132a6b1b351b251732161b0))).map Grid.toRows)
private def box23068_14_gram67_run0 : Option (Grid 12) := box23068_14_gram67_run0Rows.map Grid.ofRows
private theorem box23068_14_gram67_run0_eq : (box23068_14_gram65_right.bind (run row23068Orientation.signs 23 0x732171a4a174a132713274b1b781b7517321a3b871a4a16487a3a273ba327532a1327132a6b1b351b251732161b0)) = box23068_14_gram67_run0 := by decide +kernel

private theorem box23068_14_gram67_run : box23068_14_gram65_right.bind (run row23068Orientation.signs 23 0x732171a4a174a132713274b1b781b7517321a3b871a4a16487a3a273ba327532a1327132a6b1b351b251732161b0) = box23068_14_gram67_run0 :=
  box23068_14_gram67_run0_eq

def box23068_14_gram67 : Tree 12 := .close 23 0x732171a4a174a132713274b1b781b7517321a3b871a4a16487a3a273ba327532a1327132a6b1b351b251732161b0
private theorem box23068_14_gram67_checked : box23068_14_gram67.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram67_run (by decide +kernel)

def box23068_14_gram65 : Tree 12 := .split 94 0xa3b871a4a164a273ba32a132a6b0a3b8a064a273a053ba32a5324051a6b0a3b8a064a273a053ba32a532a6b1a3b8a273ba32a132a3b8a1b4a273ba3254b1b490a3b8a273ba32a0514051a6b8a3b8a573a273ba3254b1b490a3b8a273ba32a3b8a273ba71b740a3b8a1b47194ba714051b4907450a1b471947094b73275327132703286b154b1ba71405161b0b490b960b4607450321071947094a1846052b73275327132703254b1b351b251b0514051b46074503250215084305310 1 11 (80926252685086) box23068_14_gram66 box23068_14_gram67
private theorem box23068_14_gram65_checked : box23068_14_gram65.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram65_run box23068_14_gram65_left_eq box23068_14_gram65_right_eq box23068_14_gram66_checked box23068_14_gram67_checked

private def box23068_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram64_right.bind (run row23068Orientation.signs 32 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71b751a1b47194745354b1ba71b7514321b4604297a1b4719474534051432142977453b7327532713254b1923191b0b960b4603210b3514351b251b05121505310))).map Grid.toRows)
private def box23068_14_gram68_run0 : Option (Grid 12) := box23068_14_gram68_run0Rows.map Grid.ofRows
private theorem box23068_14_gram68_run0_eq : (box23068_14_gram64_right.bind (run row23068Orientation.signs 32 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71b751a1b47194745354b1ba71b7514321b4604297a1b4719474534051432142977453b7327532713254b1923191b0b960b4603210b3514351b251b05121505310)) = box23068_14_gram68_run0 := by decide +kernel

private def box23068_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram68_run0.bind (run row23068Orientation.signs 20 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71))).map Grid.toRows)
private def box23068_14_gram68_run32 : Option (Grid 12) := box23068_14_gram68_run32Rows.map Grid.ofRows
private theorem box23068_14_gram68_run32_eq : (box23068_14_gram68_run0.bind (run row23068Orientation.signs 20 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71)) = box23068_14_gram68_run32 := by decide +kernel

private theorem box23068_14_gram68_run : box23068_14_gram64_right.bind (run row23068Orientation.signs 52 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71b751a1b47194745354b1ba71b7514321b4604297a1b4719474534051432142977453b7327532713254b1923191b0b960b4603210b3514351b251b05121505310) = box23068_14_gram68_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71b751a1b47194745354b1ba71b7514321b4604297a1b4719474534051432142977453b7327532713254b1923191b0b960b4603210b3514351b251b05121505310 box23068_14_gram68_run0_eq (box23068_14_gram68_run32_eq)

private def box23068_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram68_run32 0 0 1 11 (80926252685086) false).map Grid.toRows)
private def box23068_14_gram68_left : Option (Grid 12) := box23068_14_gram68_leftRows.map Grid.ofRows
private theorem box23068_14_gram68_left_eq : splitChild? row23068Orientation.signs box23068_14_gram68_run32 0 0 1 11 (80926252685086) false = box23068_14_gram68_left := by decide +kernel

private def box23068_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram68_run32 0 0 1 11 (80926252685086) true).map Grid.toRows)
private def box23068_14_gram68_right : Option (Grid 12) := box23068_14_gram68_rightRows.map Grid.ofRows
private theorem box23068_14_gram68_right_eq : splitChild? row23068Orientation.signs box23068_14_gram68_run32 0 0 1 11 (80926252685086) true = box23068_14_gram68_right := by decide +kernel

private def box23068_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram68_left.bind (run row23068Orientation.signs 32 0x21a4a19442a3a2734273a173745343a24371a271732191b0b960a3b871a4a194a9536052ba32a532a13265b142b1954191b0a9b8a3b898b3a273ba3254b161b0b960b310a3b8a273ba32b351b251b051))).map Grid.toRows)
private def box23068_14_gram69_run0 : Option (Grid 12) := box23068_14_gram69_run0Rows.map Grid.ofRows
private theorem box23068_14_gram69_run0_eq : (box23068_14_gram68_left.bind (run row23068Orientation.signs 32 0x21a4a19442a3a2734273a173745343a24371a271732191b0b960a3b871a4a194a9536052ba32a532a13265b142b1954191b0a9b8a3b898b3a273ba3254b161b0b960b310a3b8a273ba32b351b251b051)) = box23068_14_gram69_run0 := by decide +kernel

private def box23068_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram69_run0.bind (run row23068Orientation.signs 8 0x21a4a19442a3a2734273a173745343a2))).map Grid.toRows)
private def box23068_14_gram69_run32 : Option (Grid 12) := box23068_14_gram69_run32Rows.map Grid.ofRows
private theorem box23068_14_gram69_run32_eq : (box23068_14_gram69_run0.bind (run row23068Orientation.signs 8 0x21a4a19442a3a2734273a173745343a2)) = box23068_14_gram69_run32 := by decide +kernel

private theorem box23068_14_gram69_run : box23068_14_gram68_left.bind (run row23068Orientation.signs 40 0x21a4a19442a3a2734273a173745343a24371a271732191b0b960a3b871a4a194a9536052ba32a532a13265b142b1954191b0a9b8a3b898b3a273ba3254b161b0b960b310a3b8a273ba32b351b251b051) = box23068_14_gram69_run32 :=
  run_from_eq row23068Orientation.signs 32 8 0x21a4a19442a3a2734273a173745343a24371a271732191b0b960a3b871a4a194a9536052ba32a532a13265b142b1954191b0a9b8a3b898b3a273ba3254b161b0b960b310a3b8a273ba32b351b251b051 box23068_14_gram69_run0_eq (box23068_14_gram69_run32_eq)

def box23068_14_gram69 : Tree 12 := .close 40 0x21a4a19442a3a2734273a173745343a24371a271732191b0b960a3b871a4a194a9536052ba32a532a13265b142b1954191b0a9b8a3b898b3a273ba3254b161b0b960b310a3b8a273ba32b351b251b051
private theorem box23068_14_gram69_checked : box23068_14_gram69.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram69_run (by decide +kernel)

private def box23068_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram68_right.bind (run row23068Orientation.signs 32 0x71a4a174a173745343a27532713273214321a3b8429771a4a194ba32a13274b154b142b1a9b8a3b898b3a273ba32923191b0b960b460b310a3b8a273ba32b732b351b251b051))).map Grid.toRows)
private def box23068_14_gram70_run0 : Option (Grid 12) := box23068_14_gram70_run0Rows.map Grid.ofRows
private theorem box23068_14_gram70_run0_eq : (box23068_14_gram68_right.bind (run row23068Orientation.signs 32 0x71a4a174a173745343a27532713273214321a3b8429771a4a194ba32a13274b154b142b1a9b8a3b898b3a273ba32923191b0b960b460b310a3b8a273ba32b732b351b251b051)) = box23068_14_gram70_run0 := by decide +kernel

private def box23068_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram70_run0.bind (run row23068Orientation.signs 3 0x71a4a174a173))).map Grid.toRows)
private def box23068_14_gram70_run32 : Option (Grid 12) := box23068_14_gram70_run32Rows.map Grid.ofRows
private theorem box23068_14_gram70_run32_eq : (box23068_14_gram70_run0.bind (run row23068Orientation.signs 3 0x71a4a174a173)) = box23068_14_gram70_run32 := by decide +kernel

private theorem box23068_14_gram70_run : box23068_14_gram68_right.bind (run row23068Orientation.signs 35 0x71a4a174a173745343a27532713273214321a3b8429771a4a194ba32a13274b154b142b1a9b8a3b898b3a273ba32923191b0b960b460b310a3b8a273ba32b732b351b251b051) = box23068_14_gram70_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0x71a4a174a173745343a27532713273214321a3b8429771a4a194ba32a13274b154b142b1a9b8a3b898b3a273ba32923191b0b960b460b310a3b8a273ba32b732b351b251b051 box23068_14_gram70_run0_eq (box23068_14_gram70_run32_eq)

def box23068_14_gram70 : Tree 12 := .close 35 0x71a4a174a173745343a27532713273214321a3b8429771a4a194ba32a13274b154b142b1a9b8a3b898b3a273ba32923191b0b960b460b310a3b8a273ba32b732b351b251b051
private theorem box23068_14_gram70_checked : box23068_14_gram70.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram70_run (by decide +kernel)

def box23068_14_gram68 : Tree 12 := .split 52 0xa3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8a273ba32a3b8ba32a273a3b8ba71b751a1b47194745354b1ba71b7514321b4604297a1b4719474534051432142977453b7327532713254b1923191b0b960b4603210b3514351b251b05121505310 1 11 (80926252685086) box23068_14_gram69 box23068_14_gram70
private theorem box23068_14_gram68_checked : box23068_14_gram68.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram68_run box23068_14_gram68_left_eq box23068_14_gram68_right_eq box23068_14_gram69_checked box23068_14_gram70_checked

def box23068_14_gram64 : Tree 12 := .split 14 0x70944351405154b1b460405154b143b091b0b960b4607460b351b051 0 5 (182474960777063) box23068_14_gram65 box23068_14_gram68
private theorem box23068_14_gram64_checked : box23068_14_gram64.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram64_run box23068_14_gram64_left_eq box23068_14_gram64_right_eq box23068_14_gram65_checked box23068_14_gram68_checked

def box23068_14_gram56 : Tree 12 := .split 6 0x61b56052753265b032505310 1 11 (77449726656661) box23068_14_gram57 box23068_14_gram64
theorem box23068_14_gram56_checked : box23068_14_gram56.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram56_run box23068_14_gram56_left_eq box23068_14_gram56_right_eq box23068_14_gram57_checked box23068_14_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

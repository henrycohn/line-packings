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
private def box23068_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram72_right.bind (run row23068Orientation.signs 4 0x43b0b460b310b051))).map Grid.toRows)
private def box23068_15_gram80_run0 : Option (Grid 12) := box23068_15_gram80_run0Rows.map Grid.ofRows
private theorem box23068_15_gram80_run0_eq : (box23068_15_gram72_right.bind (run row23068Orientation.signs 4 0x43b0b460b310b051)) = box23068_15_gram80_run0 := by decide +kernel

private theorem box23068_15_gram80_run : box23068_15_gram72_right.bind (run row23068Orientation.signs 4 0x43b0b460b310b051) = box23068_15_gram80_run0 :=
  box23068_15_gram80_run0_eq

private def box23068_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram80_run0 0 0 0 5 (182839308721013) false).map Grid.toRows)
private def box23068_15_gram80_left : Option (Grid 12) := box23068_15_gram80_leftRows.map Grid.ofRows
private theorem box23068_15_gram80_left_eq : splitChild? row23068Orientation.signs box23068_15_gram80_run0 0 0 0 5 (182839308721013) false = box23068_15_gram80_left := by decide +kernel

private def box23068_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram80_run0 0 0 0 5 (182839308721013) true).map Grid.toRows)
private def box23068_15_gram80_right : Option (Grid 12) := box23068_15_gram80_rightRows.map Grid.ofRows
private theorem box23068_15_gram80_right_eq : splitChild? row23068Orientation.signs box23068_15_gram80_run0 0 0 0 5 (182839308721013) true = box23068_15_gram80_right := by decide +kernel

private def box23068_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram80_left.bind (run row23068Orientation.signs 32 0x71947094a18454b1b46074508430709443514051b73275327132703254b191b0b490b960b4607450321060527532703254b180b1b351b251b051325021505310))).map Grid.toRows)
private def box23068_15_gram81_run0 : Option (Grid 12) := box23068_15_gram81_run0Rows.map Grid.ofRows
private theorem box23068_15_gram81_run0_eq : (box23068_15_gram80_left.bind (run row23068Orientation.signs 32 0x71947094a18454b1b46074508430709443514051b73275327132703254b191b0b490b960b4607450321060527532703254b180b1b351b251b051325021505310)) = box23068_15_gram81_run0 := by decide +kernel

private theorem box23068_15_gram81_run : box23068_15_gram80_left.bind (run row23068Orientation.signs 32 0x71947094a18454b1b46074508430709443514051b73275327132703254b191b0b490b960b4607450321060527532703254b180b1b351b251b051325021505310) = box23068_15_gram81_run0 :=
  box23068_15_gram81_run0_eq

private def box23068_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram81_run0 0 0 1 11 (81307422202642) false).map Grid.toRows)
private def box23068_15_gram81_left : Option (Grid 12) := box23068_15_gram81_leftRows.map Grid.ofRows
private theorem box23068_15_gram81_left_eq : splitChild? row23068Orientation.signs box23068_15_gram81_run0 0 0 1 11 (81307422202642) false = box23068_15_gram81_left := by decide +kernel

private def box23068_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram81_run0 0 0 1 11 (81307422202642) true).map Grid.toRows)
private def box23068_15_gram81_right : Option (Grid 12) := box23068_15_gram81_rightRows.map Grid.ofRows
private theorem box23068_15_gram81_right_eq : splitChild? row23068Orientation.signs box23068_15_gram81_run0 0 0 1 11 (81307422202642) true = box23068_15_gram81_right := by decide +kernel

private def box23068_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram81_left.bind (run row23068Orientation.signs 32 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32a9b8a3b898b3a273ba32a3b8a273ba32a3b8a273ba71a3b8a1b47194b732ba7191b061b0b490b960b4607450b31071947094b73254b1b351b251b05140517450))).map Grid.toRows)
private def box23068_15_gram82_run0 : Option (Grid 12) := box23068_15_gram82_run0Rows.map Grid.ofRows
private theorem box23068_15_gram82_run0_eq : (box23068_15_gram81_left.bind (run row23068Orientation.signs 32 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32a9b8a3b898b3a273ba32a3b8a273ba32a3b8a273ba71a3b8a1b47194b732ba7191b061b0b490b960b4607450b31071947094b73254b1b351b251b05140517450)) = box23068_15_gram82_run0 := by decide +kernel

private def box23068_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram82_run0.bind (run row23068Orientation.signs 32 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32))).map Grid.toRows)
private def box23068_15_gram82_run32 : Option (Grid 12) := box23068_15_gram82_run32Rows.map Grid.ofRows
private theorem box23068_15_gram82_run32_eq : (box23068_15_gram82_run0.bind (run row23068Orientation.signs 32 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32)) = box23068_15_gram82_run32 := by decide +kernel

private def box23068_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram82_run32.bind (run row23068Orientation.signs 11 0x732171a4a174a132713274b1b7517321a3b871a4a174))).map Grid.toRows)
private def box23068_15_gram82_run64 : Option (Grid 12) := box23068_15_gram82_run64Rows.map Grid.ofRows
private theorem box23068_15_gram82_run64_eq : (box23068_15_gram82_run32.bind (run row23068Orientation.signs 11 0x732171a4a174a132713274b1b7517321a3b871a4a174)) = box23068_15_gram82_run64 := by decide +kernel

private theorem box23068_15_gram82_run : box23068_15_gram81_left.bind (run row23068Orientation.signs 75 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32a9b8a3b898b3a273ba32a3b8a273ba32a3b8a273ba71a3b8a1b47194b732ba7191b061b0b490b960b4607450b31071947094b73254b1b351b251b05140517450) = box23068_15_gram82_run64 :=
  run_from_eq row23068Orientation.signs 32 43 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32a9b8a3b898b3a273ba32a3b8a273ba32a3b8a273ba71a3b8a1b47194b732ba7191b061b0b490b960b4607450b31071947094b73254b1b351b251b05140517450 box23068_15_gram82_run0_eq (run_from_eq row23068Orientation.signs 32 11 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32 box23068_15_gram82_run32_eq (box23068_15_gram82_run64_eq))

def box23068_15_gram82 : Tree 12 := .close 75 0x732171a4a174a132713274b1b7517321a3b871a4a174a164a2737532a1327132a6b174b1ba71b7517321a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b1a621a3b8a273ba32a132a3b8a194a273ba32a9b8a3b898b3a273ba32a3b8a273ba32a3b8a273ba71a3b8a1b47194b732ba7191b061b0b490b960b4607450b31071947094b73254b1b351b251b05140517450
private theorem box23068_15_gram82_checked : box23068_15_gram82.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram82_run (by decide +kernel)

private def box23068_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram81_right.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8a2736052ba324051a3b8a273ba32a3b8a273ba71a3b8a1b47194b73265b154b1ba7161b0b490b960b4607450b31071947094b73274b154b1b351b251b0514051))).map Grid.toRows)
private def box23068_15_gram83_run0 : Option (Grid 12) := box23068_15_gram83_run0Rows.map Grid.ofRows
private theorem box23068_15_gram83_run0_eq : (box23068_15_gram81_right.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8a2736052ba324051a3b8a273ba32a3b8a273ba71a3b8a1b47194b73265b154b1ba7161b0b490b960b4607450b31071947094b73274b154b1b351b251b0514051)) = box23068_15_gram83_run0 := by decide +kernel

private def box23068_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram83_run0.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8))).map Grid.toRows)
private def box23068_15_gram83_run32 : Option (Grid 12) := box23068_15_gram83_run32Rows.map Grid.ofRows
private theorem box23068_15_gram83_run32_eq : (box23068_15_gram83_run0.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8)) = box23068_15_gram83_run32 := by decide +kernel

private def box23068_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram83_run32.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1))).map Grid.toRows)
private def box23068_15_gram83_run64 : Option (Grid 12) := box23068_15_gram83_run64Rows.map Grid.ofRows
private theorem box23068_15_gram83_run64_eq : (box23068_15_gram83_run32.bind (run row23068Orientation.signs 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1)) = box23068_15_gram83_run64 := by decide +kernel

private theorem box23068_15_gram83_run : box23068_15_gram81_right.bind (run row23068Orientation.signs 96 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8a2736052ba324051a3b8a273ba32a3b8a273ba71a3b8a1b47194b73265b154b1ba7161b0b490b960b4607450b31071947094b73274b154b1b351b251b0514051) = box23068_15_gram83_run64 :=
  run_from_eq row23068Orientation.signs 32 64 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8a2736052ba324051a3b8a273ba32a3b8a273ba71a3b8a1b47194b73265b154b1ba7161b0b490b960b4607450b31071947094b73274b154b1b351b251b0514051 box23068_15_gram83_run0_eq (run_from_eq row23068Orientation.signs 32 32 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8 box23068_15_gram83_run32_eq (box23068_15_gram83_run64_eq))

def box23068_15_gram83 : Tree 12 := .close 96 0x215454a342a3a5735473a273427343a27532a5b143717321a3b842a771a4a174a573a273ba32a132713274b1b7517321b740a3b871a4a164a273ba32a132a6b1a3b8a164a273ba32a132a6b154b1405161b0b460a3b8a164a2736052ba32a132a6b165b154b142b1a6717640a3b84297a1b4a273ba32a13261b0b490b460a3b8a2736052ba324051a3b8a273ba32a3b8a273ba71a3b8a1b47194b73265b154b1ba7161b0b490b960b4607450b31071947094b73274b154b1b351b251b0514051
private theorem box23068_15_gram83_checked : box23068_15_gram83.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram83_run (by decide +kernel)

def box23068_15_gram81 : Tree 12 := .split 32 0x71947094a18454b1b46074508430709443514051b73275327132703254b191b0b490b960b4607450321060527532703254b180b1b351b251b051325021505310 1 11 (81307422202642) box23068_15_gram82 box23068_15_gram83
private theorem box23068_15_gram81_checked : box23068_15_gram81.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram81_run box23068_15_gram81_left_eq box23068_15_gram81_right_eq box23068_15_gram82_checked box23068_15_gram83_checked

private def box23068_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram80_right.bind (run row23068Orientation.signs 21 0x4297a184745384304351405154b1b46040517532713254b1923191b0b960b46032108053b05121505310))).map Grid.toRows)
private def box23068_15_gram84_run0 : Option (Grid 12) := box23068_15_gram84_run0Rows.map Grid.ofRows
private theorem box23068_15_gram84_run0_eq : (box23068_15_gram80_right.bind (run row23068Orientation.signs 21 0x4297a184745384304351405154b1b46040517532713254b1923191b0b960b46032108053b05121505310)) = box23068_15_gram84_run0 := by decide +kernel

private theorem box23068_15_gram84_run : box23068_15_gram80_right.bind (run row23068Orientation.signs 21 0x4297a184745384304351405154b1b46040517532713254b1923191b0b960b46032108053b05121505310) = box23068_15_gram84_run0 :=
  box23068_15_gram84_run0_eq

private def box23068_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram84_run0 0 0 1 11 (81307422202642) false).map Grid.toRows)
private def box23068_15_gram84_left : Option (Grid 12) := box23068_15_gram84_leftRows.map Grid.ofRows
private theorem box23068_15_gram84_left_eq : splitChild? row23068Orientation.signs box23068_15_gram84_run0 0 0 1 11 (81307422202642) false = box23068_15_gram84_left := by decide +kernel

private def box23068_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram84_run0 0 0 1 11 (81307422202642) true).map Grid.toRows)
private def box23068_15_gram84_right : Option (Grid 12) := box23068_15_gram84_rightRows.map Grid.ofRows
private theorem box23068_15_gram84_right_eq : splitChild? row23068Orientation.signs box23068_15_gram84_run0 0 0 1 11 (81307422202642) true = box23068_15_gram84_right := by decide +kernel

private def box23068_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram84_left.bind (run row23068Orientation.signs 32 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1ba71435140519231432191b061b0b960b4604297a1b4719474536052b73265b154b1ba7143514051923191b061b0b960b460b3107194b73254b1b351b251b051))).map Grid.toRows)
private def box23068_15_gram85_run0 : Option (Grid 12) := box23068_15_gram85_run0Rows.map Grid.ofRows
private theorem box23068_15_gram85_run0_eq : (box23068_15_gram84_left.bind (run row23068Orientation.signs 32 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1ba71435140519231432191b061b0b960b4604297a1b4719474536052b73265b154b1ba7143514051923191b061b0b960b460b3107194b73254b1b351b251b051)) = box23068_15_gram85_run0 := by decide +kernel

private def box23068_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram85_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1))).map Grid.toRows)
private def box23068_15_gram85_run32 : Option (Grid 12) := box23068_15_gram85_run32Rows.map Grid.ofRows
private theorem box23068_15_gram85_run32_eq : (box23068_15_gram85_run0.bind (run row23068Orientation.signs 32 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1)) = box23068_15_gram85_run32 := by decide +kernel

private def box23068_15_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram85_run32.bind (run row23068Orientation.signs 31 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0))).map Grid.toRows)
private def box23068_15_gram85_run64 : Option (Grid 12) := box23068_15_gram85_run64Rows.map Grid.ofRows
private theorem box23068_15_gram85_run64_eq : (box23068_15_gram85_run32.bind (run row23068Orientation.signs 31 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0)) = box23068_15_gram85_run64 := by decide +kernel

private theorem box23068_15_gram85_run : box23068_15_gram84_left.bind (run row23068Orientation.signs 95 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1ba71435140519231432191b061b0b960b4604297a1b4719474536052b73265b154b1ba7143514051923191b061b0b960b460b3107194b73254b1b351b251b051) = box23068_15_gram85_run64 :=
  run_from_eq row23068Orientation.signs 32 63 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1ba71435140519231432191b061b0b960b4604297a1b4719474536052b73265b154b1ba7143514051923191b061b0b960b460b3107194b73254b1b351b251b051 box23068_15_gram85_run0_eq (run_from_eq row23068Orientation.signs 32 31 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1 box23068_15_gram85_run32_eq (box23068_15_gram85_run64_eq))

private def box23068_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram85_run64 0 0 0 5 (185525263613855) false).map Grid.toRows)
private def box23068_15_gram85_left : Option (Grid 12) := box23068_15_gram85_leftRows.map Grid.ofRows
private theorem box23068_15_gram85_left_eq : splitChild? row23068Orientation.signs box23068_15_gram85_run64 0 0 0 5 (185525263613855) false = box23068_15_gram85_left := by decide +kernel

private def box23068_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram85_run64 0 0 0 5 (185525263613855) true).map Grid.toRows)
private def box23068_15_gram85_right : Option (Grid 12) := box23068_15_gram85_rightRows.map Grid.ofRows
private theorem box23068_15_gram85_right_eq : splitChild? row23068Orientation.signs box23068_15_gram85_run64 0 0 0 5 (185525263613855) true = box23068_15_gram85_right := by decide +kernel

private def box23068_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram85_left.bind (run row23068Orientation.signs 17 0xa273a24343a242b173214321a3b8429771a4ba32a132b351b2519231325021505310))).map Grid.toRows)
private def box23068_15_gram86_run0 : Option (Grid 12) := box23068_15_gram86_run0Rows.map Grid.ofRows
private theorem box23068_15_gram86_run0_eq : (box23068_15_gram85_left.bind (run row23068Orientation.signs 17 0xa273a24343a242b173214321a3b8429771a4ba32a132b351b2519231325021505310)) = box23068_15_gram86_run0 := by decide +kernel

private theorem box23068_15_gram86_run : box23068_15_gram85_left.bind (run row23068Orientation.signs 17 0xa273a24343a242b173214321a3b8429771a4ba32a132b351b2519231325021505310) = box23068_15_gram86_run0 :=
  box23068_15_gram86_run0_eq

def box23068_15_gram86 : Tree 12 := .close 17 0xa273a24343a242b173214321a3b8429771a4ba32a132b351b2519231325021505310
private theorem box23068_15_gram86_checked : box23068_15_gram86.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram86_run (by decide +kernel)

private def box23068_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram85_right.bind (run row23068Orientation.signs 32 0xa24343a2a34242b14371a271745154217321b4603210a3b8429771a4a19474536052ba327532a1327132b3514351b2514251405192317321432191b0b960325021505310))).map Grid.toRows)
private def box23068_15_gram87_run0 : Option (Grid 12) := box23068_15_gram87_run0Rows.map Grid.ofRows
private theorem box23068_15_gram87_run0_eq : (box23068_15_gram85_right.bind (run row23068Orientation.signs 32 0xa24343a2a34242b14371a271745154217321b4603210a3b8429771a4a19474536052ba327532a1327132b3514351b2514251405192317321432191b0b960325021505310)) = box23068_15_gram87_run0 := by decide +kernel

private def box23068_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram87_run0.bind (run row23068Orientation.signs 2 0xa24343a2))).map Grid.toRows)
private def box23068_15_gram87_run32 : Option (Grid 12) := box23068_15_gram87_run32Rows.map Grid.ofRows
private theorem box23068_15_gram87_run32_eq : (box23068_15_gram87_run0.bind (run row23068Orientation.signs 2 0xa24343a2)) = box23068_15_gram87_run32 := by decide +kernel

private theorem box23068_15_gram87_run : box23068_15_gram85_right.bind (run row23068Orientation.signs 34 0xa24343a2a34242b14371a271745154217321b4603210a3b8429771a4a19474536052ba327532a1327132b3514351b2514251405192317321432191b0b960325021505310) = box23068_15_gram87_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0xa24343a2a34242b14371a271745154217321b4603210a3b8429771a4a19474536052ba327532a1327132b3514351b2514251405192317321432191b0b960325021505310 box23068_15_gram87_run0_eq (box23068_15_gram87_run32_eq)

def box23068_15_gram87 : Tree 12 := .close 34 0xa24343a2a34242b14371a271745154217321b4603210a3b8429771a4a19474536052ba327532a1327132b3514351b2514251405192317321432191b0b960325021505310
private theorem box23068_15_gram87_checked : box23068_15_gram87.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram87_run (by decide +kernel)

def box23068_15_gram85 : Tree 12 := .split 95 0xa3b871a4a194a273a9536052ba32a532a13265b1954191b061b0a9b8a3b898b3a273ba32b960a3b8a2736052ba32a3b8a273ba32a3b8a273ba3265b161b0a3b8a2736052ba32a3b8a273ba32a3b8a27365b1ba7161b0a3b8a1b471947453605265b154b1ba71432161b0b490b960b4604297a1b471947453605265b154b1ba71435140519231432191b061b0b960b4604297a1b4719474536052b73265b154b1ba7143514051923191b061b0b960b460b3107194b73254b1b351b251b051 0 5 (185525263613855) box23068_15_gram86 box23068_15_gram87
private theorem box23068_15_gram85_checked : box23068_15_gram85.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram85_run box23068_15_gram85_left_eq box23068_15_gram85_right_eq box23068_15_gram86_checked box23068_15_gram87_checked

private def box23068_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram84_right.bind (run row23068Orientation.signs 32 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273605286b165b1ba71405161b0a3b8a1b4719474536052b73265b154b1ba7143519231432191b061b0b960b460b310429771947453b73254b1b351b251b0514321))).map Grid.toRows)
private def box23068_15_gram88_run0 : Option (Grid 12) := box23068_15_gram88_run0Rows.map Grid.ofRows
private theorem box23068_15_gram88_run0_eq : (box23068_15_gram84_right.bind (run row23068Orientation.signs 32 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273605286b165b1ba71405161b0a3b8a1b4719474536052b73265b154b1ba7143519231432191b061b0b960b460b310429771947453b73254b1b351b251b0514321)) = box23068_15_gram88_run0 := by decide +kernel

private def box23068_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram88_run0.bind (run row23068Orientation.signs 32 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273))).map Grid.toRows)
private def box23068_15_gram88_run32 : Option (Grid 12) := box23068_15_gram88_run32Rows.map Grid.ofRows
private theorem box23068_15_gram88_run32_eq : (box23068_15_gram88_run0.bind (run row23068Orientation.signs 32 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273)) = box23068_15_gram88_run32 := by decide +kernel

private def box23068_15_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram88_run32.bind (run row23068Orientation.signs 26 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b1))).map Grid.toRows)
private def box23068_15_gram88_run64 : Option (Grid 12) := box23068_15_gram88_run64Rows.map Grid.ofRows
private theorem box23068_15_gram88_run64_eq : (box23068_15_gram88_run32.bind (run row23068Orientation.signs 26 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b1)) = box23068_15_gram88_run64 := by decide +kernel

private theorem box23068_15_gram88_run : box23068_15_gram84_right.bind (run row23068Orientation.signs 90 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273605286b165b1ba71405161b0a3b8a1b4719474536052b73265b154b1ba7143519231432191b061b0b960b460b310429771947453b73254b1b351b251b0514321) = box23068_15_gram88_run64 :=
  run_from_eq row23068Orientation.signs 32 58 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273605286b165b1ba71405161b0a3b8a1b4719474536052b73265b154b1ba7143519231432191b061b0b960b460b310429771947453b73254b1b351b251b0514321 box23068_15_gram88_run0_eq (run_from_eq row23068Orientation.signs 32 26 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273 box23068_15_gram88_run32_eq (box23068_15_gram88_run64_eq))

private def box23068_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram88_run64 0 0 0 5 (185525263613855) false).map Grid.toRows)
private def box23068_15_gram88_left : Option (Grid 12) := box23068_15_gram88_leftRows.map Grid.ofRows
private theorem box23068_15_gram88_left_eq : splitChild? row23068Orientation.signs box23068_15_gram88_run64 0 0 0 5 (185525263613855) false = box23068_15_gram88_left := by decide +kernel

private def box23068_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram88_run64 0 0 0 5 (185525263613855) true).map Grid.toRows)
private def box23068_15_gram88_right : Option (Grid 12) := box23068_15_gram88_rightRows.map Grid.ofRows
private theorem box23068_15_gram88_right_eq : splitChild? row23068Orientation.signs box23068_15_gram88_run64 0 0 0 5 (185525263613855) true = box23068_15_gram88_right := by decide +kernel

private def box23068_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram88_left.bind (run row23068Orientation.signs 31 0xa34242b14371a2713271745154217321b460a3b871a4a1744273745343a26052ba327532a132713242b1b351b251b0515421732143214250325021505310))).map Grid.toRows)
private def box23068_15_gram89_run0 : Option (Grid 12) := box23068_15_gram89_run0Rows.map Grid.ofRows
private theorem box23068_15_gram89_run0_eq : (box23068_15_gram88_left.bind (run row23068Orientation.signs 31 0xa34242b14371a2713271745154217321b460a3b871a4a1744273745343a26052ba327532a132713242b1b351b251b0515421732143214250325021505310)) = box23068_15_gram89_run0 := by decide +kernel

private theorem box23068_15_gram89_run : box23068_15_gram88_left.bind (run row23068Orientation.signs 31 0xa34242b14371a2713271745154217321b460a3b871a4a1744273745343a26052ba327532a132713242b1b351b251b0515421732143214250325021505310) = box23068_15_gram89_run0 :=
  box23068_15_gram89_run0_eq

def box23068_15_gram89 : Tree 12 := .close 31 0xa34242b14371a2713271745154217321b460a3b871a4a1744273745343a26052ba327532a132713242b1b351b251b0515421732143214250325021505310
private theorem box23068_15_gram89_checked : box23068_15_gram89.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram89_run (by decide +kernel)

private def box23068_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram88_right.bind (run row23068Orientation.signs 11 0x732171a4a17474537532a13273214321325021505310))).map Grid.toRows)
private def box23068_15_gram90_run0 : Option (Grid 12) := box23068_15_gram90_run0Rows.map Grid.ofRows
private theorem box23068_15_gram90_run0_eq : (box23068_15_gram88_right.bind (run row23068Orientation.signs 11 0x732171a4a17474537532a13273214321325021505310)) = box23068_15_gram90_run0 := by decide +kernel

private theorem box23068_15_gram90_run : box23068_15_gram88_right.bind (run row23068Orientation.signs 11 0x732171a4a17474537532a13273214321325021505310) = box23068_15_gram90_run0 :=
  box23068_15_gram90_run0_eq

def box23068_15_gram90 : Tree 12 := .close 11 0x732171a4a17474537532a13273214321325021505310
private theorem box23068_15_gram90_checked : box23068_15_gram90.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram90_run (by decide +kernel)

def box23068_15_gram88 : Tree 12 := .split 90 0xa3b8429771a4a164a273ba32a132a6b174b154b1b751b460a3b871a4a164a273ba32a132a6b14051a3b8a164a273ba32a132a6b154b161b0b460a3b8a194a2736052ba32a13265b1a3b8a273ba32a9b8a3b8a273ba32a3b898b3a273ba32a3b8a273ba32a3b8a273ba3261b0b960a6b8a3b8a273605286b165b1ba71405161b0a3b8a1b4719474536052b73265b154b1ba7143519231432191b061b0b960b460b310429771947453b73254b1b351b251b0514321 0 5 (185525263613855) box23068_15_gram89 box23068_15_gram90
private theorem box23068_15_gram88_checked : box23068_15_gram88.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram88_run box23068_15_gram88_left_eq box23068_15_gram88_right_eq box23068_15_gram89_checked box23068_15_gram90_checked

def box23068_15_gram84 : Tree 12 := .split 21 0x4297a184745384304351405154b1b46040517532713254b1923191b0b960b46032108053b05121505310 1 11 (81307422202642) box23068_15_gram85 box23068_15_gram88
private theorem box23068_15_gram84_checked : box23068_15_gram84.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram84_run box23068_15_gram84_left_eq box23068_15_gram84_right_eq box23068_15_gram85_checked box23068_15_gram88_checked

def box23068_15_gram80 : Tree 12 := .split 4 0x43b0b460b310b051 0 5 (182839308721013) box23068_15_gram81 box23068_15_gram84
theorem box23068_15_gram80_checked : box23068_15_gram80.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram80_run box23068_15_gram80_left_eq box23068_15_gram80_right_eq box23068_15_gram81_checked box23068_15_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_12_gram257_run : box12133_12_gram256_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram256_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram256_left

private def box12133_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_left 0 0 4 8 (102312193020560) false).map Grid.toRows)
private def box12133_12_gram257_left : Option (Grid 12) := box12133_12_gram257_leftRows.map Grid.ofRows
private theorem box12133_12_gram257_left_eq : splitChild? row12133Orientation.signs box12133_12_gram256_left 0 0 4 8 (102312193020560) false = box12133_12_gram257_left := by decide +kernel

private def box12133_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_left 0 0 4 8 (102312193020560) true).map Grid.toRows)
private def box12133_12_gram257_right : Option (Grid 12) := box12133_12_gram257_rightRows.map Grid.ofRows
private theorem box12133_12_gram257_right_eq : splitChild? row12133Orientation.signs box12133_12_gram256_left 0 0 4 8 (102312193020560) true = box12133_12_gram257_right := by decide +kernel

private theorem box12133_12_gram258_run : box12133_12_gram257_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram257_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram257_left

private def box12133_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram257_left 0 0 1 10 (163089952817594) false).map Grid.toRows)
private def box12133_12_gram258_left : Option (Grid 12) := box12133_12_gram258_leftRows.map Grid.ofRows
private theorem box12133_12_gram258_left_eq : splitChild? row12133Orientation.signs box12133_12_gram257_left 0 0 1 10 (163089952817594) false = box12133_12_gram258_left := by decide +kernel

private def box12133_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram257_left 0 0 1 10 (163089952817594) true).map Grid.toRows)
private def box12133_12_gram258_right : Option (Grid 12) := box12133_12_gram258_rightRows.map Grid.ofRows
private theorem box12133_12_gram258_right_eq : splitChild? row12133Orientation.signs box12133_12_gram257_left 0 0 1 10 (163089952817594) true = box12133_12_gram258_right := by decide +kernel

private theorem box12133_12_gram259_run : box12133_12_gram258_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram258_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram258_left

private def box12133_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram258_left 0 0 1 8 (75137100611486) false).map Grid.toRows)
private def box12133_12_gram259_left : Option (Grid 12) := box12133_12_gram259_leftRows.map Grid.ofRows
private theorem box12133_12_gram259_left_eq : splitChild? row12133Orientation.signs box12133_12_gram258_left 0 0 1 8 (75137100611486) false = box12133_12_gram259_left := by decide +kernel

private def box12133_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram258_left 0 0 1 8 (75137100611486) true).map Grid.toRows)
private def box12133_12_gram259_right : Option (Grid 12) := box12133_12_gram259_rightRows.map Grid.ofRows
private theorem box12133_12_gram259_right_eq : splitChild? row12133Orientation.signs box12133_12_gram258_left 0 0 1 8 (75137100611486) true = box12133_12_gram259_right := by decide +kernel

private def box12133_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram259_left.bind (run row12133Orientation.signs 4 0xa041431061834081))).map Grid.toRows)
private def box12133_12_gram260_run0 : Option (Grid 12) := box12133_12_gram260_run0Rows.map Grid.ofRows
private theorem box12133_12_gram260_run0_eq : (box12133_12_gram259_left.bind (run row12133Orientation.signs 4 0xa041431061834081)) = box12133_12_gram260_run0 := by decide +kernel

private theorem box12133_12_gram260_run : box12133_12_gram259_left.bind (run row12133Orientation.signs 4 0xa041431061834081) = box12133_12_gram260_run0 :=
  box12133_12_gram260_run0_eq

private def box12133_12_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram260_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram260_left : Option (Grid 12) := box12133_12_gram260_leftRows.map Grid.ofRows
private theorem box12133_12_gram260_left_eq : splitChild? row12133Orientation.signs box12133_12_gram260_run0 0 0 4 8 (64450177252509) false = box12133_12_gram260_left := by decide +kernel

private def box12133_12_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram260_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram260_right : Option (Grid 12) := box12133_12_gram260_rightRows.map Grid.ofRows
private theorem box12133_12_gram260_right_eq : splitChild? row12133Orientation.signs box12133_12_gram260_run0 0 0 4 8 (64450177252509) true = box12133_12_gram260_right := by decide +kernel

private def box12133_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram260_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_12_gram261_run0 : Option (Grid 12) := box12133_12_gram261_run0Rows.map Grid.ofRows
private theorem box12133_12_gram261_run0_eq : (box12133_12_gram260_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_12_gram261_run0 := by decide +kernel

private theorem box12133_12_gram261_run : box12133_12_gram260_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_12_gram261_run0 :=
  box12133_12_gram261_run0_eq

private def box12133_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram261_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram261_left : Option (Grid 12) := box12133_12_gram261_leftRows.map Grid.ofRows
private theorem box12133_12_gram261_left_eq : splitChild? row12133Orientation.signs box12133_12_gram261_run0 0 0 1 10 (140339654262071) false = box12133_12_gram261_left := by decide +kernel

private def box12133_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram261_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram261_right : Option (Grid 12) := box12133_12_gram261_rightRows.map Grid.ofRows
private theorem box12133_12_gram261_right_eq : splitChild? row12133Orientation.signs box12133_12_gram261_run0 0 0 1 10 (140339654262071) true = box12133_12_gram261_right := by decide +kernel

private theorem box12133_12_gram262_run : box12133_12_gram261_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram261_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram261_left

private def box12133_12_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram261_left 0 0 1 8 (52894859058627) false).map Grid.toRows)
private def box12133_12_gram262_left : Option (Grid 12) := box12133_12_gram262_leftRows.map Grid.ofRows
private theorem box12133_12_gram262_left_eq : splitChild? row12133Orientation.signs box12133_12_gram261_left 0 0 1 8 (52894859058627) false = box12133_12_gram262_left := by decide +kernel

private def box12133_12_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram261_left 0 0 1 8 (52894859058627) true).map Grid.toRows)
private def box12133_12_gram262_right : Option (Grid 12) := box12133_12_gram262_rightRows.map Grid.ofRows
private theorem box12133_12_gram262_right_eq : splitChild? row12133Orientation.signs box12133_12_gram261_left 0 0 1 8 (52894859058627) true = box12133_12_gram262_right := by decide +kernel

private def box12133_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram262_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731))).map Grid.toRows)
private def box12133_12_gram263_run0 : Option (Grid 12) := box12133_12_gram263_run0Rows.map Grid.ofRows
private theorem box12133_12_gram263_run0_eq : (box12133_12_gram262_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731)) = box12133_12_gram263_run0 := by decide +kernel

private theorem box12133_12_gram263_run : box12133_12_gram262_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731) = box12133_12_gram263_run0 :=
  box12133_12_gram263_run0_eq

def box12133_12_gram263 : Tree 12 := .close 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731
private theorem box12133_12_gram263_checked : box12133_12_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram262_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram263_run (by decide +kernel)

private def box12133_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram262_right.bind (run row12133Orientation.signs 18 0x324092a442a0a940ba81a0419041b58043104210b198b084908440818671a84187318031))).map Grid.toRows)
private def box12133_12_gram264_run0 : Option (Grid 12) := box12133_12_gram264_run0Rows.map Grid.ofRows
private theorem box12133_12_gram264_run0_eq : (box12133_12_gram262_right.bind (run row12133Orientation.signs 18 0x324092a442a0a940ba81a0419041b58043104210b198b084908440818671a84187318031)) = box12133_12_gram264_run0 := by decide +kernel

private theorem box12133_12_gram264_run : box12133_12_gram262_right.bind (run row12133Orientation.signs 18 0x324092a442a0a940ba81a0419041b58043104210b198b084908440818671a84187318031) = box12133_12_gram264_run0 :=
  box12133_12_gram264_run0_eq

private def box12133_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram264_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram264_left : Option (Grid 12) := box12133_12_gram264_leftRows.map Grid.ofRows
private theorem box12133_12_gram264_left_eq : splitChild? row12133Orientation.signs box12133_12_gram264_run0 0 0 4 8 (45519169368483) false = box12133_12_gram264_left := by decide +kernel

private def box12133_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram264_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram264_right : Option (Grid 12) := box12133_12_gram264_rightRows.map Grid.ofRows
private theorem box12133_12_gram264_right_eq : splitChild? row12133Orientation.signs box12133_12_gram264_run0 0 0 4 8 (45519169368483) true = box12133_12_gram264_right := by decide +kernel

private def box12133_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram264_left.bind (run row12133Orientation.signs 32 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498ba85a2859184b08490846084a841a840824021306420))).map Grid.toRows)
private def box12133_12_gram265_run0 : Option (Grid 12) := box12133_12_gram265_run0Rows.map Grid.ofRows
private theorem box12133_12_gram265_run0_eq : (box12133_12_gram264_left.bind (run row12133Orientation.signs 32 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498ba85a2859184b08490846084a841a840824021306420)) = box12133_12_gram265_run0 := by decide +kernel

private def box12133_12_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram265_run0.bind (run row12133Orientation.signs 12 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0))).map Grid.toRows)
private def box12133_12_gram265_run32 : Option (Grid 12) := box12133_12_gram265_run32Rows.map Grid.ofRows
private theorem box12133_12_gram265_run32_eq : (box12133_12_gram265_run0.bind (run row12133Orientation.signs 12 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0)) = box12133_12_gram265_run32 := by decide +kernel

private theorem box12133_12_gram265_run : box12133_12_gram264_left.bind (run row12133Orientation.signs 44 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498ba85a2859184b08490846084a841a840824021306420) = box12133_12_gram265_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498ba85a2859184b08490846084a841a840824021306420 box12133_12_gram265_run0_eq (box12133_12_gram265_run32_eq)

def box12133_12_gram265 : Tree 12 := .close 44 0xba21b1a0ba402130ba20321021baba85a285a0b2b062b2a0b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498ba85a2859184b08490846084a841a840824021306420
private theorem box12133_12_gram265_checked : box12133_12_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram264_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram265_run (by decide +kernel)

private def box12133_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram264_right.bind (run row12133Orientation.signs 13 0xa052a2b1b2a1a081ba4050a9b498b198ba8591849084a8402130))).map Grid.toRows)
private def box12133_12_gram266_run0 : Option (Grid 12) := box12133_12_gram266_run0Rows.map Grid.ofRows
private theorem box12133_12_gram266_run0_eq : (box12133_12_gram264_right.bind (run row12133Orientation.signs 13 0xa052a2b1b2a1a081ba4050a9b498b198ba8591849084a8402130)) = box12133_12_gram266_run0 := by decide +kernel

private theorem box12133_12_gram266_run : box12133_12_gram264_right.bind (run row12133Orientation.signs 13 0xa052a2b1b2a1a081ba4050a9b498b198ba8591849084a8402130) = box12133_12_gram266_run0 :=
  box12133_12_gram266_run0_eq

def box12133_12_gram266 : Tree 12 := .close 13 0xa052a2b1b2a1a081ba4050a9b498b198ba8591849084a8402130
private theorem box12133_12_gram266_checked : box12133_12_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram266_run (by decide +kernel)

def box12133_12_gram264 : Tree 12 := .split 18 0x324092a442a0a940ba81a0419041b58043104210b198b084908440818671a84187318031 4 8 (45519169368483) box12133_12_gram265 box12133_12_gram266
private theorem box12133_12_gram264_checked : box12133_12_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram262_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram264_run box12133_12_gram264_left_eq box12133_12_gram264_right_eq box12133_12_gram265_checked box12133_12_gram266_checked

def box12133_12_gram262 : Tree 12 := .split 0 0x0 1 8 (52894859058627) box12133_12_gram263 box12133_12_gram264
private theorem box12133_12_gram262_checked : box12133_12_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram261_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram262_run box12133_12_gram262_left_eq box12133_12_gram262_right_eq box12133_12_gram263_checked box12133_12_gram264_checked

private def box12133_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram261_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_12_gram267_run0 : Option (Grid 12) := box12133_12_gram267_run0Rows.map Grid.ofRows
private theorem box12133_12_gram267_run0_eq : (box12133_12_gram261_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_12_gram267_run0 := by decide +kernel

private theorem box12133_12_gram267_run : box12133_12_gram261_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_12_gram267_run0 :=
  box12133_12_gram267_run0_eq

private def box12133_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram267_run0 0 0 1 8 (52894859058627) false).map Grid.toRows)
private def box12133_12_gram267_left : Option (Grid 12) := box12133_12_gram267_leftRows.map Grid.ofRows
private theorem box12133_12_gram267_left_eq : splitChild? row12133Orientation.signs box12133_12_gram267_run0 0 0 1 8 (52894859058627) false = box12133_12_gram267_left := by decide +kernel

private def box12133_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram267_run0 0 0 1 8 (52894859058627) true).map Grid.toRows)
private def box12133_12_gram267_right : Option (Grid 12) := box12133_12_gram267_rightRows.map Grid.ofRows
private theorem box12133_12_gram267_right_eq : splitChild? row12133Orientation.signs box12133_12_gram267_run0 0 0 1 8 (52894859058627) true = box12133_12_gram267_right := by decide +kernel

private def box12133_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram267_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731))).map Grid.toRows)
private def box12133_12_gram268_run0 : Option (Grid 12) := box12133_12_gram268_run0Rows.map Grid.ofRows
private theorem box12133_12_gram268_run0_eq : (box12133_12_gram267_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731)) = box12133_12_gram268_run0 := by decide +kernel

private theorem box12133_12_gram268_run : box12133_12_gram267_left.bind (run row12133Orientation.signs 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731) = box12133_12_gram268_run0 :=
  box12133_12_gram268_run0_eq

def box12133_12_gram268 : Tree 12 := .close 23 0x40b3b043b062b2714310b498608472b1b78140818731843164804310648771b37483b18343814081867180418731
private theorem box12133_12_gram268_checked : box12133_12_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram267_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram268_run (by decide +kernel)

private def box12133_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram267_right.bind (run row12133Orientation.signs 32 0xa052a2b0ba4050a9b098a095ba859085b052b2a1ba81b580a250a940a84050a9b09890a5a94090a5a095ba85a940a09550a9a940a8405098a0419041b580b198b084908440818031))).map Grid.toRows)
private def box12133_12_gram269_run0 : Option (Grid 12) := box12133_12_gram269_run0Rows.map Grid.ofRows
private theorem box12133_12_gram269_run0_eq : (box12133_12_gram267_right.bind (run row12133Orientation.signs 32 0xa052a2b0ba4050a9b098a095ba859085b052b2a1ba81b580a250a940a84050a9b09890a5a94090a5a095ba85a940a09550a9a940a8405098a0419041b580b198b084908440818031)) = box12133_12_gram269_run0 := by decide +kernel

private def box12133_12_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram269_run0.bind (run row12133Orientation.signs 4 0xa052a2b0ba4050a9))).map Grid.toRows)
private def box12133_12_gram269_run32 : Option (Grid 12) := box12133_12_gram269_run32Rows.map Grid.ofRows
private theorem box12133_12_gram269_run32_eq : (box12133_12_gram269_run0.bind (run row12133Orientation.signs 4 0xa052a2b0ba4050a9)) = box12133_12_gram269_run32 := by decide +kernel

private theorem box12133_12_gram269_run : box12133_12_gram267_right.bind (run row12133Orientation.signs 36 0xa052a2b0ba4050a9b098a095ba859085b052b2a1ba81b580a250a940a84050a9b09890a5a94090a5a095ba85a940a09550a9a940a8405098a0419041b580b198b084908440818031) = box12133_12_gram269_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa052a2b0ba4050a9b098a095ba859085b052b2a1ba81b580a250a940a84050a9b09890a5a94090a5a095ba85a940a09550a9a940a8405098a0419041b580b198b084908440818031 box12133_12_gram269_run0_eq (box12133_12_gram269_run32_eq)

def box12133_12_gram269 : Tree 12 := .close 36 0xa052a2b0ba4050a9b098a095ba859085b052b2a1ba81b580a250a940a84050a9b09890a5a94090a5a095ba85a940a09550a9a940a8405098a0419041b580b198b084908440818031
private theorem box12133_12_gram269_checked : box12133_12_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram267_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram269_run (by decide +kernel)

def box12133_12_gram267 : Tree 12 := .split 1 0x91a4 1 8 (52894859058627) box12133_12_gram268 box12133_12_gram269
private theorem box12133_12_gram267_checked : box12133_12_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram261_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram267_run box12133_12_gram267_left_eq box12133_12_gram267_right_eq box12133_12_gram268_checked box12133_12_gram269_checked

def box12133_12_gram261 : Tree 12 := .split 1 0xb498 1 10 (140339654262071) box12133_12_gram262 box12133_12_gram267
private theorem box12133_12_gram261_checked : box12133_12_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram260_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram261_run box12133_12_gram261_left_eq box12133_12_gram261_right_eq box12133_12_gram262_checked box12133_12_gram267_checked

private def box12133_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram260_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba859184b084814372b1b271804170314031a840b5404310509871b3b04372b1ba81a0819041b7314031a840431054b8b498b1989184b084a0434381708140818041))).map Grid.toRows)
private def box12133_12_gram270_run0 : Option (Grid 12) := box12133_12_gram270_run0Rows.map Grid.ofRows
private theorem box12133_12_gram270_run0_eq : (box12133_12_gram260_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba859184b084814372b1b271804170314031a840b5404310509871b3b04372b1ba81a0819041b7314031a840431054b8b498b1989184b084a0434381708140818041)) = box12133_12_gram270_run0 := by decide +kernel

private def box12133_12_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram270_run0.bind (run row12133Orientation.signs 8 0xa2b1b2a1a27121b0ba40b198b076ba85))).map Grid.toRows)
private def box12133_12_gram270_run32 : Option (Grid 12) := box12133_12_gram270_run32Rows.map Grid.ofRows
private theorem box12133_12_gram270_run32_eq : (box12133_12_gram270_run0.bind (run row12133Orientation.signs 8 0xa2b1b2a1a27121b0ba40b198b076ba85)) = box12133_12_gram270_run32 := by decide +kernel

private theorem box12133_12_gram270_run : box12133_12_gram260_right.bind (run row12133Orientation.signs 40 0xa2b1b2a1a27121b0ba40b198b076ba859184b084814372b1b271804170314031a840b5404310509871b3b04372b1ba81a0819041b7314031a840431054b8b498b1989184b084a0434381708140818041) = box12133_12_gram270_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xa2b1b2a1a27121b0ba40b198b076ba859184b084814372b1b271804170314031a840b5404310509871b3b04372b1ba81a0819041b7314031a840431054b8b498b1989184b084a0434381708140818041 box12133_12_gram270_run0_eq (box12133_12_gram270_run32_eq)

def box12133_12_gram270 : Tree 12 := .close 40 0xa2b1b2a1a27121b0ba40b198b076ba859184b084814372b1b271804170314031a840b5404310509871b3b04372b1ba81a0819041b7314031a840431054b8b498b1989184b084a0434381708140818041
private theorem box12133_12_gram270_checked : box12133_12_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram260_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram270_run (by decide +kernel)

def box12133_12_gram260 : Tree 12 := .split 4 0xa041431061834081 4 8 (64450177252509) box12133_12_gram261 box12133_12_gram270
private theorem box12133_12_gram260_checked : box12133_12_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram259_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram260_run box12133_12_gram260_left_eq box12133_12_gram260_right_eq box12133_12_gram261_checked box12133_12_gram270_checked

private def box12133_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram259_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_12_gram271_run0 : Option (Grid 12) := box12133_12_gram271_run0Rows.map Grid.ofRows
private theorem box12133_12_gram271_run0_eq : (box12133_12_gram259_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_12_gram271_run0 := by decide +kernel

private theorem box12133_12_gram271_run : box12133_12_gram259_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_12_gram271_run0 :=
  box12133_12_gram271_run0_eq

private def box12133_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram271_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram271_left : Option (Grid 12) := box12133_12_gram271_leftRows.map Grid.ofRows
private theorem box12133_12_gram271_left_eq : splitChild? row12133Orientation.signs box12133_12_gram271_run0 0 0 4 8 (64450177252509) false = box12133_12_gram271_left := by decide +kernel

private def box12133_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram271_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram271_right : Option (Grid 12) := box12133_12_gram271_rightRows.map Grid.ofRows
private theorem box12133_12_gram271_right_eq : splitChild? row12133Orientation.signs box12133_12_gram271_run0 0 0 4 8 (64450177252509) true = box12133_12_gram271_right := by decide +kernel

private def box12133_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram271_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_12_gram272_run0 : Option (Grid 12) := box12133_12_gram272_run0Rows.map Grid.ofRows
private theorem box12133_12_gram272_run0_eq : (box12133_12_gram271_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_12_gram272_run0 := by decide +kernel

private theorem box12133_12_gram272_run : box12133_12_gram271_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_12_gram272_run0 :=
  box12133_12_gram272_run0_eq

private def box12133_12_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram272_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram272_left : Option (Grid 12) := box12133_12_gram272_leftRows.map Grid.ofRows
private theorem box12133_12_gram272_left_eq : splitChild? row12133Orientation.signs box12133_12_gram272_run0 0 0 1 10 (140339654262071) false = box12133_12_gram272_left := by decide +kernel

private def box12133_12_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram272_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram272_right : Option (Grid 12) := box12133_12_gram272_rightRows.map Grid.ofRows
private theorem box12133_12_gram272_right_eq : splitChild? row12133Orientation.signs box12133_12_gram272_run0 0 0 1 10 (140339654262071) true = box12133_12_gram272_right := by decide +kernel

private theorem box12133_12_gram273_run : box12133_12_gram272_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram272_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram272_left

private def box12133_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram272_left 0 0 1 8 (97379342164345) false).map Grid.toRows)
private def box12133_12_gram273_left : Option (Grid 12) := box12133_12_gram273_leftRows.map Grid.ofRows
private theorem box12133_12_gram273_left_eq : splitChild? row12133Orientation.signs box12133_12_gram272_left 0 0 1 8 (97379342164345) false = box12133_12_gram273_left := by decide +kernel

private def box12133_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram272_left 0 0 1 8 (97379342164345) true).map Grid.toRows)
private def box12133_12_gram273_right : Option (Grid 12) := box12133_12_gram273_rightRows.map Grid.ofRows
private theorem box12133_12_gram273_right_eq : splitChild? row12133Orientation.signs box12133_12_gram272_left 0 0 1 8 (97379342164345) true = box12133_12_gram273_right := by decide +kernel

private def box12133_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram273_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031))).map Grid.toRows)
private def box12133_12_gram274_run0 : Option (Grid 12) := box12133_12_gram274_run0Rows.map Grid.ofRows
private theorem box12133_12_gram274_run0_eq : (box12133_12_gram273_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031)) = box12133_12_gram274_run0 := by decide +kernel

private theorem box12133_12_gram274_run : box12133_12_gram273_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031) = box12133_12_gram274_run0 :=
  box12133_12_gram274_run0_eq

private def box12133_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram274_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram274_left : Option (Grid 12) := box12133_12_gram274_leftRows.map Grid.ofRows
private theorem box12133_12_gram274_left_eq : splitChild? row12133Orientation.signs box12133_12_gram274_run0 0 0 4 8 (45519169368483) false = box12133_12_gram274_left := by decide +kernel

private def box12133_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram274_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram274_right : Option (Grid 12) := box12133_12_gram274_rightRows.map Grid.ofRows
private theorem box12133_12_gram274_right_eq : splitChild? row12133Orientation.signs box12133_12_gram274_run0 0 0 4 8 (45519169368483) true = box12133_12_gram274_right := by decide +kernel

private def box12133_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram274_left.bind (run row12133Orientation.signs 32 0xb120b21021b3b1a2b062ba326032b2a12130321021baa285824042102130324042a554b8ba85b58050a9b084a341a940b498b19891849084ba814381a841a840))).map Grid.toRows)
private def box12133_12_gram275_run0 : Option (Grid 12) := box12133_12_gram275_run0Rows.map Grid.ofRows
private theorem box12133_12_gram275_run0_eq : (box12133_12_gram274_left.bind (run row12133Orientation.signs 32 0xb120b21021b3b1a2b062ba326032b2a12130321021baa285824042102130324042a554b8ba85b58050a9b084a341a940b498b19891849084ba814381a841a840)) = box12133_12_gram275_run0 := by decide +kernel

private theorem box12133_12_gram275_run : box12133_12_gram274_left.bind (run row12133Orientation.signs 32 0xb120b21021b3b1a2b062ba326032b2a12130321021baa285824042102130324042a554b8ba85b58050a9b084a341a940b498b19891849084ba814381a841a840) = box12133_12_gram275_run0 :=
  box12133_12_gram275_run0_eq

def box12133_12_gram275 : Tree 12 := .close 32 0xb120b21021b3b1a2b062ba326032b2a12130321021baa285824042102130324042a554b8ba85b58050a9b084a341a940b498b19891849084ba814381a841a840
private theorem box12133_12_gram275_checked : box12133_12_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram274_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram275_run (by decide +kernel)

private def box12133_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram274_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940a840b498b098509890844081))).map Grid.toRows)
private def box12133_12_gram276_run0 : Option (Grid 12) := box12133_12_gram276_run0Rows.map Grid.ofRows
private theorem box12133_12_gram276_run0_eq : (box12133_12_gram274_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940a840b498b098509890844081)) = box12133_12_gram276_run0 := by decide +kernel

private theorem box12133_12_gram276_run : box12133_12_gram274_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940a840b498b098509890844081) = box12133_12_gram276_run0 :=
  box12133_12_gram276_run0_eq

def box12133_12_gram276 : Tree 12 := .close 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940a840b498b098509890844081
private theorem box12133_12_gram276_checked : box12133_12_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram274_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram276_run (by decide +kernel)

def box12133_12_gram274 : Tree 12 := .split 6 0xa0414210b198908140818031 4 8 (45519169368483) box12133_12_gram275 box12133_12_gram276
private theorem box12133_12_gram274_checked : box12133_12_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram273_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram274_run box12133_12_gram274_left_eq box12133_12_gram274_right_eq box12133_12_gram275_checked box12133_12_gram276_checked

private def box12133_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram273_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031))).map Grid.toRows)
private def box12133_12_gram277_run0 : Option (Grid 12) := box12133_12_gram277_run0Rows.map Grid.ofRows
private theorem box12133_12_gram277_run0_eq : (box12133_12_gram273_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031)) = box12133_12_gram277_run0 := by decide +kernel

private theorem box12133_12_gram277_run : box12133_12_gram273_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031) = box12133_12_gram277_run0 :=
  box12133_12_gram277_run0_eq

private def box12133_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram277_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram277_left : Option (Grid 12) := box12133_12_gram277_leftRows.map Grid.ofRows
private theorem box12133_12_gram277_left_eq : splitChild? row12133Orientation.signs box12133_12_gram277_run0 0 0 4 8 (45519169368483) false = box12133_12_gram277_left := by decide +kernel

private def box12133_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram277_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram277_right : Option (Grid 12) := box12133_12_gram277_rightRows.map Grid.ofRows
private theorem box12133_12_gram277_right_eq : splitChild? row12133Orientation.signs box12133_12_gram277_run0 0 0 4 8 (45519169368483) true = box12133_12_gram277_right := by decide +kernel

private def box12133_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram277_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a454b8ba85b58151a951a4a94154b851b8b498b198b09891849084ba81a841))).map Grid.toRows)
private def box12133_12_gram278_run0 : Option (Grid 12) := box12133_12_gram278_run0Rows.map Grid.ofRows
private theorem box12133_12_gram278_run0_eq : (box12133_12_gram277_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a454b8ba85b58151a951a4a94154b851b8b498b198b09891849084ba81a841)) = box12133_12_gram278_run0 := by decide +kernel

private theorem box12133_12_gram278_run : box12133_12_gram277_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a454b8ba85b58151a951a4a94154b851b8b498b198b09891849084ba81a841) = box12133_12_gram278_run0 :=
  box12133_12_gram278_run0_eq

def box12133_12_gram278 : Tree 12 := .close 21 0xb052b2a1b5815081a25151a454b8ba85b58151a951a4a94154b851b8b498b198b09891849084ba81a841
private theorem box12133_12_gram278_checked : box12133_12_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram277_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram278_run (by decide +kernel)

private def box12133_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram277_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a3b4a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841))).map Grid.toRows)
private def box12133_12_gram279_run0 : Option (Grid 12) := box12133_12_gram279_run0Rows.map Grid.ofRows
private theorem box12133_12_gram279_run0_eq : (box12133_12_gram277_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a3b4a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841)) = box12133_12_gram279_run0 := by decide +kernel

private def box12133_12_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram279_run0.bind (run row12133Orientation.signs 5 0xba32a3b1a2b1b2a1a251))).map Grid.toRows)
private def box12133_12_gram279_run32 : Option (Grid 12) := box12133_12_gram279_run32Rows.map Grid.ofRows
private theorem box12133_12_gram279_run32_eq : (box12133_12_gram279_run0.bind (run row12133Orientation.signs 5 0xba32a3b1a2b1b2a1a251)) = box12133_12_gram279_run32 := by decide +kernel

private theorem box12133_12_gram279_run : box12133_12_gram277_right.bind (run row12133Orientation.signs 37 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a3b4a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841) = box12133_12_gram279_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a3b4a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841 box12133_12_gram279_run0_eq (box12133_12_gram279_run32_eq)

def box12133_12_gram279 : Tree 12 := .close 37 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a3b4a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841
private theorem box12133_12_gram279_checked : box12133_12_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram277_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram279_run (by decide +kernel)

def box12133_12_gram277 : Tree 12 := .split 7 0xb580b198b0985098908490818031 4 8 (45519169368483) box12133_12_gram278 box12133_12_gram279
private theorem box12133_12_gram277_checked : box12133_12_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram273_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram277_run box12133_12_gram277_left_eq box12133_12_gram277_right_eq box12133_12_gram278_checked box12133_12_gram279_checked

def box12133_12_gram273 : Tree 12 := .split 0 0x0 1 8 (97379342164345) box12133_12_gram274 box12133_12_gram277
private theorem box12133_12_gram273_checked : box12133_12_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram272_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram273_run box12133_12_gram273_left_eq box12133_12_gram273_right_eq box12133_12_gram274_checked box12133_12_gram277_checked

private def box12133_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram272_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_12_gram280_run0 : Option (Grid 12) := box12133_12_gram280_run0Rows.map Grid.ofRows
private theorem box12133_12_gram280_run0_eq : (box12133_12_gram272_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_12_gram280_run0 := by decide +kernel

private theorem box12133_12_gram280_run : box12133_12_gram272_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_12_gram280_run0 :=
  box12133_12_gram280_run0_eq

private def box12133_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram280_run0 0 0 1 8 (97379342164345) false).map Grid.toRows)
private def box12133_12_gram280_left : Option (Grid 12) := box12133_12_gram280_leftRows.map Grid.ofRows
private theorem box12133_12_gram280_left_eq : splitChild? row12133Orientation.signs box12133_12_gram280_run0 0 0 1 8 (97379342164345) false = box12133_12_gram280_left := by decide +kernel

private def box12133_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram280_run0 0 0 1 8 (97379342164345) true).map Grid.toRows)
private def box12133_12_gram280_right : Option (Grid 12) := box12133_12_gram280_rightRows.map Grid.ofRows
private theorem box12133_12_gram280_right_eq : splitChild? row12133Orientation.signs box12133_12_gram280_run0 0 0 1 8 (97379342164345) true = box12133_12_gram280_right := by decide +kernel

private def box12133_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram280_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031))).map Grid.toRows)
private def box12133_12_gram281_run0 : Option (Grid 12) := box12133_12_gram281_run0Rows.map Grid.ofRows
private theorem box12133_12_gram281_run0_eq : (box12133_12_gram280_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031)) = box12133_12_gram281_run0 := by decide +kernel

private theorem box12133_12_gram281_run : box12133_12_gram280_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031) = box12133_12_gram281_run0 :=
  box12133_12_gram281_run0_eq

private def box12133_12_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram281_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram281_left : Option (Grid 12) := box12133_12_gram281_leftRows.map Grid.ofRows
private theorem box12133_12_gram281_left_eq : splitChild? row12133Orientation.signs box12133_12_gram281_run0 0 0 4 8 (45519169368483) false = box12133_12_gram281_left := by decide +kernel

private def box12133_12_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram281_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram281_right : Option (Grid 12) := box12133_12_gram281_rightRows.map Grid.ofRows
private theorem box12133_12_gram281_right_eq : splitChild? row12133Orientation.signs box12133_12_gram281_run0 0 0 4 8 (45519169368483) true = box12133_12_gram281_right := by decide +kernel

private def box12133_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram281_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_12_gram282_run0 : Option (Grid 12) := box12133_12_gram282_run0Rows.map Grid.ofRows
private theorem box12133_12_gram282_run0_eq : (box12133_12_gram281_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_12_gram282_run0 := by decide +kernel

private theorem box12133_12_gram282_run : box12133_12_gram281_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_12_gram282_run0 :=
  box12133_12_gram282_run0_eq

def box12133_12_gram282 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_12_gram282_checked : box12133_12_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram282_run (by decide +kernel)

private def box12133_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram281_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081))).map Grid.toRows)
private def box12133_12_gram283_run0 : Option (Grid 12) := box12133_12_gram283_run0Rows.map Grid.ofRows
private theorem box12133_12_gram283_run0_eq : (box12133_12_gram281_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081)) = box12133_12_gram283_run0 := by decide +kernel

private theorem box12133_12_gram283_run : box12133_12_gram281_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081) = box12133_12_gram283_run0 :=
  box12133_12_gram283_run0_eq

def box12133_12_gram283 : Tree 12 := .close 8 0xa054a04154a054b8b498509890844081
private theorem box12133_12_gram283_checked : box12133_12_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram281_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram283_run (by decide +kernel)

def box12133_12_gram281 : Tree 12 := .split 10 0xb58151a4a0415490b19850989084908140818031 4 8 (45519169368483) box12133_12_gram282 box12133_12_gram283
private theorem box12133_12_gram281_checked : box12133_12_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram280_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram281_run box12133_12_gram281_left_eq box12133_12_gram281_right_eq box12133_12_gram282_checked box12133_12_gram283_checked

private def box12133_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram280_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031))).map Grid.toRows)
private def box12133_12_gram284_run0 : Option (Grid 12) := box12133_12_gram284_run0Rows.map Grid.ofRows
private theorem box12133_12_gram284_run0_eq : (box12133_12_gram280_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031)) = box12133_12_gram284_run0 := by decide +kernel

private theorem box12133_12_gram284_run : box12133_12_gram280_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031) = box12133_12_gram284_run0 :=
  box12133_12_gram284_run0_eq

def box12133_12_gram284 : Tree 12 := .close 21 0xb052b2a1b5815081a25151a9ba8551a4ba81a941b580548051b8b198b0985098918490849081a8418031
private theorem box12133_12_gram284_checked : box12133_12_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram280_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram284_run (by decide +kernel)

def box12133_12_gram280 : Tree 12 := .split 1 0x91a4 1 8 (97379342164345) box12133_12_gram281 box12133_12_gram284
private theorem box12133_12_gram280_checked : box12133_12_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram272_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram280_run box12133_12_gram280_left_eq box12133_12_gram280_right_eq box12133_12_gram281_checked box12133_12_gram284_checked

def box12133_12_gram272 : Tree 12 := .split 1 0x9184 1 10 (140339654262071) box12133_12_gram273 box12133_12_gram280
private theorem box12133_12_gram272_checked : box12133_12_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram271_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram272_run box12133_12_gram272_left_eq box12133_12_gram272_right_eq box12133_12_gram273_checked box12133_12_gram280_checked

private def box12133_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram271_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841))).map Grid.toRows)
private def box12133_12_gram285_run0 : Option (Grid 12) := box12133_12_gram285_run0Rows.map Grid.ofRows
private theorem box12133_12_gram285_run0_eq : (box12133_12_gram271_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841)) = box12133_12_gram285_run0 := by decide +kernel

private theorem box12133_12_gram285_run : box12133_12_gram271_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841) = box12133_12_gram285_run0 :=
  box12133_12_gram285_run0_eq

private def box12133_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram285_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram285_left : Option (Grid 12) := box12133_12_gram285_leftRows.map Grid.ofRows
private theorem box12133_12_gram285_left_eq : splitChild? row12133Orientation.signs box12133_12_gram285_run0 0 0 1 10 (140339654262071) false = box12133_12_gram285_left := by decide +kernel

private def box12133_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram285_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram285_right : Option (Grid 12) := box12133_12_gram285_rightRows.map Grid.ofRows
private theorem box12133_12_gram285_right_eq : splitChild? row12133Orientation.signs box12133_12_gram285_run0 0 0 1 10 (140339654262071) true = box12133_12_gram285_right := by decide +kernel

private def box12133_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram285_left.bind (run row12133Orientation.signs 3 0xba84a841a041))).map Grid.toRows)
private def box12133_12_gram286_run0 : Option (Grid 12) := box12133_12_gram286_run0Rows.map Grid.ofRows
private theorem box12133_12_gram286_run0_eq : (box12133_12_gram285_left.bind (run row12133Orientation.signs 3 0xba84a841a041)) = box12133_12_gram286_run0 := by decide +kernel

private theorem box12133_12_gram286_run : box12133_12_gram285_left.bind (run row12133Orientation.signs 3 0xba84a841a041) = box12133_12_gram286_run0 :=
  box12133_12_gram286_run0_eq

private def box12133_12_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram286_run0 0 0 1 8 (97379342164345) false).map Grid.toRows)
private def box12133_12_gram286_left : Option (Grid 12) := box12133_12_gram286_leftRows.map Grid.ofRows
private theorem box12133_12_gram286_left_eq : splitChild? row12133Orientation.signs box12133_12_gram286_run0 0 0 1 8 (97379342164345) false = box12133_12_gram286_left := by decide +kernel

private def box12133_12_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram286_run0 0 0 1 8 (97379342164345) true).map Grid.toRows)
private def box12133_12_gram286_right : Option (Grid 12) := box12133_12_gram286_rightRows.map Grid.ofRows
private theorem box12133_12_gram286_right_eq : splitChild? row12133Orientation.signs box12133_12_gram286_run0 0 0 1 8 (97379342164345) true = box12133_12_gram286_right := by decide +kernel

private def box12133_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram286_left.bind (run row12133Orientation.signs 27 0xa950a94050989085a0b450b450a49054b05254a054b8b5985098a0b4905454a054909580ba405098ba85ba849084a0814081a8418031))).map Grid.toRows)
private def box12133_12_gram287_run0 : Option (Grid 12) := box12133_12_gram287_run0Rows.map Grid.ofRows
private theorem box12133_12_gram287_run0_eq : (box12133_12_gram286_left.bind (run row12133Orientation.signs 27 0xa950a94050989085a0b450b450a49054b05254a054b8b5985098a0b4905454a054909580ba405098ba85ba849084a0814081a8418031)) = box12133_12_gram287_run0 := by decide +kernel

private theorem box12133_12_gram287_run : box12133_12_gram286_left.bind (run row12133Orientation.signs 27 0xa950a94050989085a0b450b450a49054b05254a054b8b5985098a0b4905454a054909580ba405098ba85ba849084a0814081a8418031) = box12133_12_gram287_run0 :=
  box12133_12_gram287_run0_eq

def box12133_12_gram287 : Tree 12 := .close 27 0xa950a94050989085a0b450b450a49054b05254a054b8b5985098a0b4905454a054909580ba405098ba85ba849084a0814081a8418031
private theorem box12133_12_gram287_checked : box12133_12_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram286_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram287_run (by decide +kernel)

private def box12133_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram286_right.bind (run row12133Orientation.signs 31 0xba41ba2121b021a0a210b1989185a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4ba41b5809580b280a850b1985098ba85b08490844081a8418031))).map Grid.toRows)
private def box12133_12_gram288_run0 : Option (Grid 12) := box12133_12_gram288_run0Rows.map Grid.ofRows
private theorem box12133_12_gram288_run0_eq : (box12133_12_gram286_right.bind (run row12133Orientation.signs 31 0xba41ba2121b021a0a210b1989185a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4ba41b5809580b280a850b1985098ba85b08490844081a8418031)) = box12133_12_gram288_run0 := by decide +kernel

private theorem box12133_12_gram288_run : box12133_12_gram286_right.bind (run row12133Orientation.signs 31 0xba41ba2121b021a0a210b1989185a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4ba41b5809580b280a850b1985098ba85b08490844081a8418031) = box12133_12_gram288_run0 :=
  box12133_12_gram288_run0_eq

def box12133_12_gram288 : Tree 12 := .close 31 0xba41ba2121b021a0a210b1989185a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4ba41b5809580b280a850b1985098ba85b08490844081a8418031
private theorem box12133_12_gram288_checked : box12133_12_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram286_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram288_run (by decide +kernel)

def box12133_12_gram286 : Tree 12 := .split 3 0xba84a841a041 1 8 (97379342164345) box12133_12_gram287 box12133_12_gram288
private theorem box12133_12_gram286_checked : box12133_12_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram285_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram286_run box12133_12_gram286_left_eq box12133_12_gram286_right_eq box12133_12_gram287_checked box12133_12_gram288_checked

private def box12133_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram285_right.bind (run row12133Orientation.signs 17 0xa2b1a2712130321021a772b1b271ba41b731b1a471b3ba85b1a4a840ba85a841a041))).map Grid.toRows)
private def box12133_12_gram289_run0 : Option (Grid 12) := box12133_12_gram289_run0Rows.map Grid.ofRows
private theorem box12133_12_gram289_run0_eq : (box12133_12_gram285_right.bind (run row12133Orientation.signs 17 0xa2b1a2712130321021a772b1b271ba41b731b1a471b3ba85b1a4a840ba85a841a041)) = box12133_12_gram289_run0 := by decide +kernel

private theorem box12133_12_gram289_run : box12133_12_gram285_right.bind (run row12133Orientation.signs 17 0xa2b1a2712130321021a772b1b271ba41b731b1a471b3ba85b1a4a840ba85a841a041) = box12133_12_gram289_run0 :=
  box12133_12_gram289_run0_eq

def box12133_12_gram289 : Tree 12 := .close 17 0xa2b1a2712130321021a772b1b271ba41b731b1a471b3ba85b1a4a840ba85a841a041
private theorem box12133_12_gram289_checked : box12133_12_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram285_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram289_run (by decide +kernel)

def box12133_12_gram285 : Tree 12 := .split 8 0xb580ba84b0849041b49891844081a841 1 10 (140339654262071) box12133_12_gram286 box12133_12_gram289
private theorem box12133_12_gram285_checked : box12133_12_gram285.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram271_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram285_run box12133_12_gram285_left_eq box12133_12_gram285_right_eq box12133_12_gram286_checked box12133_12_gram289_checked

def box12133_12_gram271 : Tree 12 := .split 3 0x904140818031 4 8 (64450177252509) box12133_12_gram272 box12133_12_gram285
private theorem box12133_12_gram271_checked : box12133_12_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram259_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram271_run box12133_12_gram271_left_eq box12133_12_gram271_right_eq box12133_12_gram272_checked box12133_12_gram285_checked

def box12133_12_gram259 : Tree 12 := .split 0 0x0 1 8 (75137100611486) box12133_12_gram260 box12133_12_gram271
private theorem box12133_12_gram259_checked : box12133_12_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram258_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram259_run box12133_12_gram259_left_eq box12133_12_gram259_right_eq box12133_12_gram260_checked box12133_12_gram271_checked

private def box12133_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram258_right.bind (run row12133Orientation.signs 2 0xba71a041))).map Grid.toRows)
private def box12133_12_gram290_run0 : Option (Grid 12) := box12133_12_gram290_run0Rows.map Grid.ofRows
private theorem box12133_12_gram290_run0_eq : (box12133_12_gram258_right.bind (run row12133Orientation.signs 2 0xba71a041)) = box12133_12_gram290_run0 := by decide +kernel

private theorem box12133_12_gram290_run : box12133_12_gram258_right.bind (run row12133Orientation.signs 2 0xba71a041) = box12133_12_gram290_run0 :=
  box12133_12_gram290_run0_eq

private def box12133_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram290_run0 0 0 1 8 (75137100611486) false).map Grid.toRows)
private def box12133_12_gram290_left : Option (Grid 12) := box12133_12_gram290_leftRows.map Grid.ofRows
private theorem box12133_12_gram290_left_eq : splitChild? row12133Orientation.signs box12133_12_gram290_run0 0 0 1 8 (75137100611486) false = box12133_12_gram290_left := by decide +kernel

private def box12133_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram290_run0 0 0 1 8 (75137100611486) true).map Grid.toRows)
private def box12133_12_gram290_right : Option (Grid 12) := box12133_12_gram290_rightRows.map Grid.ofRows
private theorem box12133_12_gram290_right_eq : splitChild? row12133Orientation.signs box12133_12_gram290_run0 0 0 1 8 (75137100611486) true = box12133_12_gram290_right := by decide +kernel

private def box12133_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram290_left.bind (run row12133Orientation.signs 31 0xb19891a48073a0719041a98091a471a370a3a071a3419041a980431070814081a071904191a48073a98070a3a3419041431091a4438170814081a8318731))).map Grid.toRows)
private def box12133_12_gram291_run0 : Option (Grid 12) := box12133_12_gram291_run0Rows.map Grid.ofRows
private theorem box12133_12_gram291_run0_eq : (box12133_12_gram290_left.bind (run row12133Orientation.signs 31 0xb19891a48073a0719041a98091a471a370a3a071a3419041a980431070814081a071904191a48073a98070a3a3419041431091a4438170814081a8318731)) = box12133_12_gram291_run0 := by decide +kernel

private theorem box12133_12_gram291_run : box12133_12_gram290_left.bind (run row12133Orientation.signs 31 0xb19891a48073a0719041a98091a471a370a3a071a3419041a980431070814081a071904191a48073a98070a3a3419041431091a4438170814081a8318731) = box12133_12_gram291_run0 :=
  box12133_12_gram291_run0_eq

private def box12133_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram291_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram291_left : Option (Grid 12) := box12133_12_gram291_leftRows.map Grid.ofRows
private theorem box12133_12_gram291_left_eq : splitChild? row12133Orientation.signs box12133_12_gram291_run0 0 0 4 8 (64450177252509) false = box12133_12_gram291_left := by decide +kernel

private def box12133_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram291_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram291_right : Option (Grid 12) := box12133_12_gram291_rightRows.map Grid.ofRows
private theorem box12133_12_gram291_right_eq : splitChild? row12133Orientation.signs box12133_12_gram291_run0 0 0 4 8 (64450177252509) true = box12133_12_gram291_right := by decide +kernel

private def box12133_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram291_left.bind (run row12133Orientation.signs 32 0xa950a94090a5a095908550a4a043408190415490a9405098908591a450a48073a0437081a341904187315490a9404310509891a490a470a4908471b374814081a980))).map Grid.toRows)
private def box12133_12_gram292_run0 : Option (Grid 12) := box12133_12_gram292_run0Rows.map Grid.ofRows
private theorem box12133_12_gram292_run0_eq : (box12133_12_gram291_left.bind (run row12133Orientation.signs 32 0xa950a94090a5a095908550a4a043408190415490a9405098908591a450a48073a0437081a341904187315490a9404310509891a490a470a4908471b374814081a980)) = box12133_12_gram292_run0 := by decide +kernel

private def box12133_12_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram292_run0.bind (run row12133Orientation.signs 1 0xa950))).map Grid.toRows)
private def box12133_12_gram292_run32 : Option (Grid 12) := box12133_12_gram292_run32Rows.map Grid.ofRows
private theorem box12133_12_gram292_run32_eq : (box12133_12_gram292_run0.bind (run row12133Orientation.signs 1 0xa950)) = box12133_12_gram292_run32 := by decide +kernel

private theorem box12133_12_gram292_run : box12133_12_gram291_left.bind (run row12133Orientation.signs 33 0xa950a94090a5a095908550a4a043408190415490a9405098908591a450a48073a0437081a341904187315490a9404310509891a490a470a4908471b374814081a980) = box12133_12_gram292_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa950a94090a5a095908550a4a043408190415490a9405098908591a450a48073a0437081a341904187315490a9404310509891a490a470a4908471b374814081a980 box12133_12_gram292_run0_eq (box12133_12_gram292_run32_eq)

def box12133_12_gram292 : Tree 12 := .close 33 0xa950a94090a5a095908550a4a043408190415490a9405098908591a450a48073a0437081a341904187315490a9404310509891a490a470a4908471b374814081a980
private theorem box12133_12_gram292_checked : box12133_12_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram291_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram292_run (by decide +kernel)

private def box12133_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram291_right.bind (run row12133Orientation.signs 6 0xa1b4ba73a341b4984381ba31))).map Grid.toRows)
private def box12133_12_gram293_run0 : Option (Grid 12) := box12133_12_gram293_run0Rows.map Grid.ofRows
private theorem box12133_12_gram293_run0_eq : (box12133_12_gram291_right.bind (run row12133Orientation.signs 6 0xa1b4ba73a341b4984381ba31)) = box12133_12_gram293_run0 := by decide +kernel

private theorem box12133_12_gram293_run : box12133_12_gram291_right.bind (run row12133Orientation.signs 6 0xa1b4ba73a341b4984381ba31) = box12133_12_gram293_run0 :=
  box12133_12_gram293_run0_eq

def box12133_12_gram293 : Tree 12 := .close 6 0xa1b4ba73a341b4984381ba31
private theorem box12133_12_gram293_checked : box12133_12_gram293.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram293_run (by decide +kernel)

def box12133_12_gram291 : Tree 12 := .split 31 0xb19891a48073a0719041a98091a471a370a3a071a3419041a980431070814081a071904191a48073a98070a3a3419041431091a4438170814081a8318731 4 8 (64450177252509) box12133_12_gram292 box12133_12_gram293
private theorem box12133_12_gram291_checked : box12133_12_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram291_run box12133_12_gram291_left_eq box12133_12_gram291_right_eq box12133_12_gram292_checked box12133_12_gram293_checked

private def box12133_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram290_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_12_gram294_run0 : Option (Grid 12) := box12133_12_gram294_run0Rows.map Grid.ofRows
private theorem box12133_12_gram294_run0_eq : (box12133_12_gram290_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_12_gram294_run0 := by decide +kernel

private theorem box12133_12_gram294_run : box12133_12_gram290_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_12_gram294_run0 :=
  box12133_12_gram294_run0_eq

private def box12133_12_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram294_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram294_left : Option (Grid 12) := box12133_12_gram294_leftRows.map Grid.ofRows
private theorem box12133_12_gram294_left_eq : splitChild? row12133Orientation.signs box12133_12_gram294_run0 0 0 4 8 (64450177252509) false = box12133_12_gram294_left := by decide +kernel

private def box12133_12_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram294_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram294_right : Option (Grid 12) := box12133_12_gram294_rightRows.map Grid.ofRows
private theorem box12133_12_gram294_right_eq : splitChild? row12133Orientation.signs box12133_12_gram294_run0 0 0 4 8 (64450177252509) true = box12133_12_gram294_right := by decide +kernel

private def box12133_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram294_left.bind (run row12133Orientation.signs 5 0x91a4a941b49891849084))).map Grid.toRows)
private def box12133_12_gram295_run0 : Option (Grid 12) := box12133_12_gram295_run0Rows.map Grid.ofRows
private theorem box12133_12_gram295_run0_eq : (box12133_12_gram294_left.bind (run row12133Orientation.signs 5 0x91a4a941b49891849084)) = box12133_12_gram295_run0 := by decide +kernel

private theorem box12133_12_gram295_run : box12133_12_gram294_left.bind (run row12133Orientation.signs 5 0x91a4a941b49891849084) = box12133_12_gram295_run0 :=
  box12133_12_gram295_run0_eq

private def box12133_12_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram295_run0 0 0 1 10 (185732408591496) false).map Grid.toRows)
private def box12133_12_gram295_left : Option (Grid 12) := box12133_12_gram295_leftRows.map Grid.ofRows
private theorem box12133_12_gram295_left_eq : splitChild? row12133Orientation.signs box12133_12_gram295_run0 0 0 1 10 (185732408591496) false = box12133_12_gram295_left := by decide +kernel

private def box12133_12_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram295_run0 0 0 1 10 (185732408591496) true).map Grid.toRows)
private def box12133_12_gram295_right : Option (Grid 12) := box12133_12_gram295_rightRows.map Grid.ofRows
private theorem box12133_12_gram295_right_eq : splitChild? row12133Orientation.signs box12133_12_gram295_run0 0 0 1 10 (185732408591496) true = box12133_12_gram295_right := by decide +kernel

private def box12133_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram295_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a1b581a25051a950a951a450a454b8b58151a454b8b58151a454b8b58151a4ba3154a05490b198b09850989081a94191a4a941a031))).map Grid.toRows)
private def box12133_12_gram296_run0 : Option (Grid 12) := box12133_12_gram296_run0Rows.map Grid.ofRows
private theorem box12133_12_gram296_run0_eq : (box12133_12_gram295_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a1b581a25051a950a951a450a454b8b58151a454b8b58151a454b8b58151a4ba3154a05490b198b09850989081a94191a4a941a031)) = box12133_12_gram296_run0 := by decide +kernel

private theorem box12133_12_gram296_run : box12133_12_gram295_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a1b581a25051a950a951a450a454b8b58151a454b8b58151a454b8b58151a4ba3154a05490b198b09850989081a94191a4a941a031) = box12133_12_gram296_run0 :=
  box12133_12_gram296_run0_eq

def box12133_12_gram296 : Tree 12 := .close 29 0x10b3b052b2a1b581a25051a950a951a450a454b8b58151a454b8b58151a454b8b58151a4ba3154a05490b198b09850989081a94191a4a941a031
private theorem box12133_12_gram296_checked : box12133_12_gram296.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram295_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram296_run (by decide +kernel)

private def box12133_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram295_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_12_gram297_run0 : Option (Grid 12) := box12133_12_gram297_run0Rows.map Grid.ofRows
private theorem box12133_12_gram297_run0_eq : (box12133_12_gram295_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_12_gram297_run0 := by decide +kernel

private theorem box12133_12_gram297_run : box12133_12_gram295_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_12_gram297_run0 :=
  box12133_12_gram297_run0_eq

def box12133_12_gram297 : Tree 12 := .close 1 0xa031
private theorem box12133_12_gram297_checked : box12133_12_gram297.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram295_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram297_run (by decide +kernel)

def box12133_12_gram295 : Tree 12 := .split 5 0x91a4a941b49891849084 1 10 (185732408591496) box12133_12_gram296 box12133_12_gram297
private theorem box12133_12_gram295_checked : box12133_12_gram295.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram294_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram295_run box12133_12_gram295_left_eq box12133_12_gram295_right_eq box12133_12_gram296_checked box12133_12_gram297_checked

private def box12133_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram294_right.bind (run row12133Orientation.signs 8 0x10a771b3b1a4ba41ba31b184b498b198))).map Grid.toRows)
private def box12133_12_gram298_run0 : Option (Grid 12) := box12133_12_gram298_run0Rows.map Grid.ofRows
private theorem box12133_12_gram298_run0_eq : (box12133_12_gram294_right.bind (run row12133Orientation.signs 8 0x10a771b3b1a4ba41ba31b184b498b198)) = box12133_12_gram298_run0 := by decide +kernel

private theorem box12133_12_gram298_run : box12133_12_gram294_right.bind (run row12133Orientation.signs 8 0x10a771b3b1a4ba41ba31b184b498b198) = box12133_12_gram298_run0 :=
  box12133_12_gram298_run0_eq

def box12133_12_gram298 : Tree 12 := .close 8 0x10a771b3b1a4ba41ba31b184b498b198
private theorem box12133_12_gram298_checked : box12133_12_gram298.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram294_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram298_run (by decide +kernel)

def box12133_12_gram294 : Tree 12 := .split 3 0x904140818031 4 8 (64450177252509) box12133_12_gram295 box12133_12_gram298
private theorem box12133_12_gram294_checked : box12133_12_gram294.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram290_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram294_run box12133_12_gram294_left_eq box12133_12_gram294_right_eq box12133_12_gram295_checked box12133_12_gram298_checked

def box12133_12_gram290 : Tree 12 := .split 2 0xba71a041 1 8 (75137100611486) box12133_12_gram291 box12133_12_gram294
private theorem box12133_12_gram290_checked : box12133_12_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram258_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram290_run box12133_12_gram290_left_eq box12133_12_gram290_right_eq box12133_12_gram291_checked box12133_12_gram294_checked

def box12133_12_gram258 : Tree 12 := .split 0 0x0 1 10 (163089952817594) box12133_12_gram259 box12133_12_gram290
private theorem box12133_12_gram258_checked : box12133_12_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram257_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram258_run box12133_12_gram258_left_eq box12133_12_gram258_right_eq box12133_12_gram259_checked box12133_12_gram290_checked

private def box12133_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram257_right.bind (run row12133Orientation.signs 32 0xa1959185a9b451b451a4a154ba4154b8b598b498519881b4b1849580b54084b954b8b4985098ba849184b0849084408184b9b498b1989041403184b9b49891844381))).map Grid.toRows)
private def box12133_12_gram299_run0 : Option (Grid 12) := box12133_12_gram299_run0Rows.map Grid.ofRows
private theorem box12133_12_gram299_run0_eq : (box12133_12_gram257_right.bind (run row12133Orientation.signs 32 0xa1959185a9b451b451a4a154ba4154b8b598b498519881b4b1849580b54084b954b8b4985098ba849184b0849084408184b9b498b1989041403184b9b49891844381)) = box12133_12_gram299_run0 := by decide +kernel

private def box12133_12_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram299_run0.bind (run row12133Orientation.signs 1 0xa195))).map Grid.toRows)
private def box12133_12_gram299_run32 : Option (Grid 12) := box12133_12_gram299_run32Rows.map Grid.ofRows
private theorem box12133_12_gram299_run32_eq : (box12133_12_gram299_run0.bind (run row12133Orientation.signs 1 0xa195)) = box12133_12_gram299_run32 := by decide +kernel

private theorem box12133_12_gram299_run : box12133_12_gram257_right.bind (run row12133Orientation.signs 33 0xa1959185a9b451b451a4a154ba4154b8b598b498519881b4b1849580b54084b954b8b4985098ba849184b0849084408184b9b498b1989041403184b9b49891844381) = box12133_12_gram299_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa1959185a9b451b451a4a154ba4154b8b598b498519881b4b1849580b54084b954b8b4985098ba849184b0849084408184b9b498b1989041403184b9b49891844381 box12133_12_gram299_run0_eq (box12133_12_gram299_run32_eq)

def box12133_12_gram299 : Tree 12 := .close 33 0xa1959185a9b451b451a4a154ba4154b8b598b498519881b4b1849580b54084b954b8b4985098ba849184b0849084408184b9b498b1989041403184b9b49891844381
private theorem box12133_12_gram299_checked : box12133_12_gram299.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram257_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram299_run (by decide +kernel)

def box12133_12_gram257 : Tree 12 := .split 0 0x0 4 8 (102312193020560) box12133_12_gram258 box12133_12_gram299
theorem box12133_12_gram257_checked : box12133_12_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram256_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram257_run box12133_12_gram257_left_eq box12133_12_gram257_right_eq box12133_12_gram258_checked box12133_12_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

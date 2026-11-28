module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.Bounds

/-! # Gram checks for row 23817 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram13_right.bind (run row23817Orientation.signs 14 0x4251a641213032106152546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_13_gram37_run0 : Option (Grid 12) := box23817_13_gram37_run0Rows.map Grid.ofRows
private theorem box23817_13_gram37_run0_eq : (box23817_13_gram13_right.bind (run row23817Orientation.signs 14 0x4251a641213032106152546142612130321061522130321021303210)) = box23817_13_gram37_run0 := by decide +kernel

private theorem box23817_13_gram37_run : box23817_13_gram13_right.bind (run row23817Orientation.signs 14 0x4251a641213032106152546142612130321061522130321021303210) = box23817_13_gram37_run0 :=
  box23817_13_gram37_run0_eq

private def box23817_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram37_run0 0 0 0 7 (154560461765288) false).map Grid.toRows)
private def box23817_13_gram37_left : Option (Grid 12) := box23817_13_gram37_leftRows.map Grid.ofRows
private theorem box23817_13_gram37_left_eq : splitChild? row23817Orientation.signs box23817_13_gram37_run0 0 0 0 7 (154560461765288) false = box23817_13_gram37_left := by decide +kernel

private def box23817_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram37_run0 0 0 0 7 (154560461765288) true).map Grid.toRows)
private def box23817_13_gram37_right : Option (Grid 12) := box23817_13_gram37_rightRows.map Grid.ofRows
private theorem box23817_13_gram37_right_eq : splitChild? row23817Orientation.signs box23817_13_gram37_run0 0 0 0 7 (154560461765288) true = box23817_13_gram37_right := by decide +kernel

private def box23817_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram37_left.bind (run row23817Orientation.signs 1 0xa072))).map Grid.toRows)
private def box23817_13_gram38_run0 : Option (Grid 12) := box23817_13_gram38_run0Rows.map Grid.ofRows
private theorem box23817_13_gram38_run0_eq : (box23817_13_gram37_left.bind (run row23817Orientation.signs 1 0xa072)) = box23817_13_gram38_run0 := by decide +kernel

private theorem box23817_13_gram38_run : box23817_13_gram37_left.bind (run row23817Orientation.signs 1 0xa072) = box23817_13_gram38_run0 :=
  box23817_13_gram38_run0_eq

private def box23817_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram38_run0 0 0 1 2 (97051552652159) false).map Grid.toRows)
private def box23817_13_gram38_left : Option (Grid 12) := box23817_13_gram38_leftRows.map Grid.ofRows
private theorem box23817_13_gram38_left_eq : splitChild? row23817Orientation.signs box23817_13_gram38_run0 0 0 1 2 (97051552652159) false = box23817_13_gram38_left := by decide +kernel

private def box23817_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram38_run0 0 0 1 2 (97051552652159) true).map Grid.toRows)
private def box23817_13_gram38_right : Option (Grid 12) := box23817_13_gram38_rightRows.map Grid.ofRows
private theorem box23817_13_gram38_right_eq : splitChild? row23817Orientation.signs box23817_13_gram38_run0 0 0 1 2 (97051552652159) true = box23817_13_gram38_right := by decide +kernel

private def box23817_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram38_left.bind (run row23817Orientation.signs 32 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176a076a061a690a176a076a641a54154214321a1764261a6417621642164b0a176b062635261526052753271324251405182317621542173215321502171203210))).map Grid.toRows)
private def box23817_13_gram39_run0 : Option (Grid 12) := box23817_13_gram39_run0Rows.map Grid.ofRows
private theorem box23817_13_gram39_run0_eq : (box23817_13_gram38_left.bind (run row23817Orientation.signs 32 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176a076a061a690a176a076a641a54154214321a1764261a6417621642164b0a176b062635261526052753271324251405182317621542173215321502171203210)) = box23817_13_gram39_run0 := by decide +kernel

private def box23817_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram39_run0.bind (run row23817Orientation.signs 32 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176))).map Grid.toRows)
private def box23817_13_gram39_run32 : Option (Grid 12) := box23817_13_gram39_run32Rows.map Grid.ofRows
private theorem box23817_13_gram39_run32_eq : (box23817_13_gram39_run0.bind (run row23817Orientation.signs 32 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176)) = box23817_13_gram39_run32 := by decide +kernel

private def box23817_13_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram39_run32.bind (run row23817Orientation.signs 9 0x21b8b296b9649264b1649243b94242619231))).map Grid.toRows)
private def box23817_13_gram39_run64 : Option (Grid 12) := box23817_13_gram39_run64Rows.map Grid.ofRows
private theorem box23817_13_gram39_run64_eq : (box23817_13_gram39_run32.bind (run row23817Orientation.signs 9 0x21b8b296b9649264b1649243b94242619231)) = box23817_13_gram39_run64 := by decide +kernel

private theorem box23817_13_gram39_run : box23817_13_gram38_left.bind (run row23817Orientation.signs 73 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176a076a061a690a176a076a641a54154214321a1764261a6417621642164b0a176b062635261526052753271324251405182317621542173215321502171203210) = box23817_13_gram39_run64 :=
  run_from_eq row23817Orientation.signs 32 41 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176a076a061a690a176a076a641a54154214321a1764261a6417621642164b0a176b062635261526052753271324251405182317621542173215321502171203210 box23817_13_gram39_run0_eq (run_from_eq row23817Orientation.signs 32 9 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176 box23817_13_gram39_run32_eq (box23817_13_gram39_run64_eq))

def box23817_13_gram39 : Tree 12 := .close 73 0x21b8b296b9649264b1649243b94242619231432194a064a0a69094609160a076a6759243904343614261a0614061a54194a064a0a690a640a576a176a076a6759043a0614061a54194a064a0a690a576a176a076a061a690a176a076a641a54154214321a1764261a6417621642164b0a176b062635261526052753271324251405182317621542173215321502171203210
private theorem box23817_13_gram39_checked : box23817_13_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box23817_13_gram39_run (by decide +kernel)

private def box23817_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram38_right.bind (run row23817Orientation.signs 14 0x73107385713253713210738575327132853173215321213071203210))).map Grid.toRows)
private def box23817_13_gram40_run0 : Option (Grid 12) := box23817_13_gram40_run0Rows.map Grid.ofRows
private theorem box23817_13_gram40_run0_eq : (box23817_13_gram38_right.bind (run row23817Orientation.signs 14 0x73107385713253713210738575327132853173215321213071203210)) = box23817_13_gram40_run0 := by decide +kernel

private theorem box23817_13_gram40_run : box23817_13_gram38_right.bind (run row23817Orientation.signs 14 0x73107385713253713210738575327132853173215321213071203210) = box23817_13_gram40_run0 :=
  box23817_13_gram40_run0_eq

def box23817_13_gram40 : Tree 12 := .close 14 0x73107385713253713210738575327132853173215321213071203210
private theorem box23817_13_gram40_checked : box23817_13_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box23817_13_gram40_run (by decide +kernel)

def box23817_13_gram38 : Tree 12 := .split 1 0xa072 1 2 (97051552652159) box23817_13_gram39 box23817_13_gram40
private theorem box23817_13_gram38_checked : box23817_13_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram38_run box23817_13_gram38_left_eq box23817_13_gram38_right_eq box23817_13_gram39_checked box23817_13_gram40_checked

private theorem box23817_13_gram41_run : box23817_13_gram37_right.bind (run row23817Orientation.signs 0 0x0) = box23817_13_gram37_right :=
  run_from_zero row23817Orientation.signs 0 box23817_13_gram37_right

private def box23817_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram37_right 0 0 1 2 (97051552652159) false).map Grid.toRows)
private def box23817_13_gram41_left : Option (Grid 12) := box23817_13_gram41_leftRows.map Grid.ofRows
private theorem box23817_13_gram41_left_eq : splitChild? row23817Orientation.signs box23817_13_gram37_right 0 0 1 2 (97051552652159) false = box23817_13_gram41_left := by decide +kernel

private def box23817_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram37_right 0 0 1 2 (97051552652159) true).map Grid.toRows)
private def box23817_13_gram41_right : Option (Grid 12) := box23817_13_gram41_rightRows.map Grid.ofRows
private theorem box23817_13_gram41_right_eq : splitChild? row23817Orientation.signs box23817_13_gram37_right 0 0 1 2 (97051552652159) true = box23817_13_gram41_right := by decide +kernel

private def box23817_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram41_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210))).map Grid.toRows)
private def box23817_13_gram42_run0 : Option (Grid 12) := box23817_13_gram42_run0Rows.map Grid.ofRows
private theorem box23817_13_gram42_run0_eq : (box23817_13_gram41_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210)) = box23817_13_gram42_run0 := by decide +kernel

private theorem box23817_13_gram42_run : box23817_13_gram41_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210) = box23817_13_gram42_run0 :=
  box23817_13_gram42_run0_eq

private def box23817_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram42_run0 0 0 0 7 (163627049110335) false).map Grid.toRows)
private def box23817_13_gram42_left : Option (Grid 12) := box23817_13_gram42_leftRows.map Grid.ofRows
private theorem box23817_13_gram42_left_eq : splitChild? row23817Orientation.signs box23817_13_gram42_run0 0 0 0 7 (163627049110335) false = box23817_13_gram42_left := by decide +kernel

private def box23817_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram42_run0 0 0 0 7 (163627049110335) true).map Grid.toRows)
private def box23817_13_gram42_right : Option (Grid 12) := box23817_13_gram42_rightRows.map Grid.ofRows
private theorem box23817_13_gram42_right_eq : splitChild? row23817Orientation.signs box23817_13_gram42_run0 0 0 0 7 (163627049110335) true = box23817_13_gram42_right := by decide +kernel

private def box23817_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram42_left.bind (run row23817Orientation.signs 32 0xa064a061406164a0a690a640a0769043a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076904394a0a690a076a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_13_gram43_run0 : Option (Grid 12) := box23817_13_gram43_run0Rows.map Grid.ofRows
private theorem box23817_13_gram43_run0_eq : (box23817_13_gram42_left.bind (run row23817Orientation.signs 32 0xa064a061406164a0a690a640a0769043a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076904394a0a690a076a690a076a690a076a07176217120)) = box23817_13_gram43_run0 := by decide +kernel

private def box23817_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram43_run0.bind (run row23817Orientation.signs 5 0xa064a061406164a0a690))).map Grid.toRows)
private def box23817_13_gram43_run32 : Option (Grid 12) := box23817_13_gram43_run32Rows.map Grid.ofRows
private theorem box23817_13_gram43_run32_eq : (box23817_13_gram43_run0.bind (run row23817Orientation.signs 5 0xa064a061406164a0a690)) = box23817_13_gram43_run32 := by decide +kernel

private theorem box23817_13_gram43_run : box23817_13_gram42_left.bind (run row23817Orientation.signs 37 0xa064a061406164a0a690a640a0769043a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076904394a0a690a076a690a076a690a076a07176217120) = box23817_13_gram43_run32 :=
  run_from_eq row23817Orientation.signs 32 5 0xa064a061406164a0a690a640a0769043a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076904394a0a690a076a690a076a690a076a07176217120 box23817_13_gram43_run0_eq (box23817_13_gram43_run32_eq)

def box23817_13_gram43 : Tree 12 := .close 37 0xa064a061406164a0a690a640a0769043a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076904394a0a690a076a690a076a690a076a07176217120
private theorem box23817_13_gram43_checked : box23817_13_gram43.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box23817_13_gram43_run (by decide +kernel)

private def box23817_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram42_right.bind (run row23817Orientation.signs 32 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690434261432194a064a0a690a07690434261406194a064a0a690a076a690a076a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_13_gram44_run0 : Option (Grid 12) := box23817_13_gram44_run0Rows.map Grid.ofRows
private theorem box23817_13_gram44_run0_eq : (box23817_13_gram42_right.bind (run row23817Orientation.signs 32 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690434261432194a064a0a690a07690434261406194a064a0a690a076a690a076a690a076a690a076a07176217120)) = box23817_13_gram44_run0 := by decide +kernel

private def box23817_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram44_run0.bind (run row23817Orientation.signs 32 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076))).map Grid.toRows)
private def box23817_13_gram44_run32 : Option (Grid 12) := box23817_13_gram44_run32Rows.map Grid.ofRows
private theorem box23817_13_gram44_run32_eq : (box23817_13_gram44_run0.bind (run row23817Orientation.signs 32 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076)) = box23817_13_gram44_run32 := by decide +kernel

private def box23817_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram44_run32.bind (run row23817Orientation.signs 1 0xa064))).map Grid.toRows)
private def box23817_13_gram44_run64 : Option (Grid 12) := box23817_13_gram44_run64Rows.map Grid.ofRows
private theorem box23817_13_gram44_run64_eq : (box23817_13_gram44_run32.bind (run row23817Orientation.signs 1 0xa064)) = box23817_13_gram44_run64 := by decide +kernel

private theorem box23817_13_gram44_run : box23817_13_gram42_right.bind (run row23817Orientation.signs 65 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690434261432194a064a0a690a07690434261406194a064a0a690a076a690a076a690a076a690a076a07176217120) = box23817_13_gram44_run64 :=
  run_from_eq row23817Orientation.signs 32 33 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690434261432194a064a0a690a07690434261406194a064a0a690a076a690a076a690a076a690a076a07176217120 box23817_13_gram44_run0_eq (run_from_eq row23817Orientation.signs 32 1 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076 box23817_13_gram44_run32_eq (box23817_13_gram44_run64_eq))

def box23817_13_gram44 : Tree 12 := .close 65 0xa064406164b064a0a690a076b0839043b342b2614261a06180614061432194a064a0a690a640a0769043b14286714261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690434261432194a064a0a690a07690434261406194a064a0a690a076a690a076a690a076a690a076a07176217120
private theorem box23817_13_gram44_checked : box23817_13_gram44.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box23817_13_gram44_run (by decide +kernel)

def box23817_13_gram42 : Tree 12 := .split 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210 0 7 (163627049110335) box23817_13_gram43 box23817_13_gram44
private theorem box23817_13_gram42_checked : box23817_13_gram42.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram42_run box23817_13_gram42_left_eq box23817_13_gram42_right_eq box23817_13_gram43_checked box23817_13_gram44_checked

private def box23817_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram41_right.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a0767385a04360524261406142514051a641853176216421542153214321502164b0213071203210a176b06261526052713242614251405176215021213071203210))).map Grid.toRows)
private def box23817_13_gram45_run0 : Option (Grid 12) := box23817_13_gram45_run0Rows.map Grid.ofRows
private theorem box23817_13_gram45_run0_eq : (box23817_13_gram41_right.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a0767385a04360524261406142514051a641853176216421542153214321502164b0213071203210a176b06261526052713242614251405176215021213071203210)) = box23817_13_gram45_run0 := by decide +kernel

private def box23817_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram45_run0.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a076))).map Grid.toRows)
private def box23817_13_gram45_run32 : Option (Grid 12) := box23817_13_gram45_run32Rows.map Grid.ofRows
private theorem box23817_13_gram45_run32_eq : (box23817_13_gram45_run0.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a076)) = box23817_13_gram45_run32 := by decide +kernel

private def box23817_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram45_run32.bind (run row23817Orientation.signs 2 0xa690a640))).map Grid.toRows)
private def box23817_13_gram45_run64 : Option (Grid 12) := box23817_13_gram45_run64Rows.map Grid.ofRows
private theorem box23817_13_gram45_run64_eq : (box23817_13_gram45_run32.bind (run row23817Orientation.signs 2 0xa690a640)) = box23817_13_gram45_run64 := by decide +kernel

private theorem box23817_13_gram45_run : box23817_13_gram41_right.bind (run row23817Orientation.signs 66 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a0767385a04360524261406142514051a641853176216421542153214321502164b0213071203210a176b06261526052713242614251405176215021213071203210) = box23817_13_gram45_run64 :=
  run_from_eq row23817Orientation.signs 32 34 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a0767385a04360524261406142514051a641853176216421542153214321502164b0213071203210a176b06261526052713242614251405176215021213071203210 box23817_13_gram45_run0_eq (run_from_eq row23817Orientation.signs 32 2 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a076 box23817_13_gram45_run32_eq (box23817_13_gram45_run64_eq))

def box23817_13_gram45 : Tree 12 := .close 66 0xa690a640a096a0769043605243614061405194a064a0a690a640a0769043a0614061762164214321502194a0a690a640a176a076635261527132a690213071203210a0767385a04360524261406142514051a641853176216421542153214321502164b0213071203210a176b06261526052713242614251405176215021213071203210
private theorem box23817_13_gram45_checked : box23817_13_gram45.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box23817_13_gram45_run (by decide +kernel)

def box23817_13_gram41 : Tree 12 := .split 0 0x0 1 2 (97051552652159) box23817_13_gram42 box23817_13_gram45
private theorem box23817_13_gram41_checked : box23817_13_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram41_run box23817_13_gram41_left_eq box23817_13_gram41_right_eq box23817_13_gram42_checked box23817_13_gram45_checked

def box23817_13_gram37 : Tree 12 := .split 14 0x4251a641213032106152546142612130321061522130321021303210 0 7 (154560461765288) box23817_13_gram38 box23817_13_gram41
theorem box23817_13_gram37_checked : box23817_13_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram37_run box23817_13_gram37_left_eq box23817_13_gram37_right_eq box23817_13_gram38_checked box23817_13_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

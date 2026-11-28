module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

/-! # Gram checks for row 23817 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram11_right.bind (run row23817Orientation.signs 11 0x71324251213032105461426161522130321021303210))).map Grid.toRows)
private def box23817_10_gram31_run0 : Option (Grid 12) := box23817_10_gram31_run0Rows.map Grid.ofRows
private theorem box23817_10_gram31_run0_eq : (box23817_10_gram11_right.bind (run row23817Orientation.signs 11 0x71324251213032105461426161522130321021303210)) = box23817_10_gram31_run0 := by decide +kernel

private theorem box23817_10_gram31_run : box23817_10_gram11_right.bind (run row23817Orientation.signs 11 0x71324251213032105461426161522130321021303210) = box23817_10_gram31_run0 :=
  box23817_10_gram31_run0_eq

private def box23817_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_run0 0 0 0 7 (152822231452243) false).map Grid.toRows)
private def box23817_10_gram31_left : Option (Grid 12) := box23817_10_gram31_leftRows.map Grid.ofRows
private theorem box23817_10_gram31_left_eq : splitChild? row23817Orientation.signs box23817_10_gram31_run0 0 0 0 7 (152822231452243) false = box23817_10_gram31_left := by decide +kernel

private def box23817_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_run0 0 0 0 7 (152822231452243) true).map Grid.toRows)
private def box23817_10_gram31_right : Option (Grid 12) := box23817_10_gram31_rightRows.map Grid.ofRows
private theorem box23817_10_gram31_right_eq : splitChild? row23817Orientation.signs box23817_10_gram31_run0 0 0 0 7 (152822231452243) true = box23817_10_gram31_right := by decide +kernel

private theorem box23817_10_gram32_run : box23817_10_gram31_left.bind (run row23817Orientation.signs 0 0x0) = box23817_10_gram31_left :=
  run_from_zero row23817Orientation.signs 0 box23817_10_gram31_left

private def box23817_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_left 0 0 1 2 (94768110133963) false).map Grid.toRows)
private def box23817_10_gram32_left : Option (Grid 12) := box23817_10_gram32_leftRows.map Grid.ofRows
private theorem box23817_10_gram32_left_eq : splitChild? row23817Orientation.signs box23817_10_gram31_left 0 0 1 2 (94768110133963) false = box23817_10_gram32_left := by decide +kernel

private def box23817_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_left 0 0 1 2 (94768110133963) true).map Grid.toRows)
private def box23817_10_gram32_right : Option (Grid 12) := box23817_10_gram32_rightRows.map Grid.ofRows
private theorem box23817_10_gram32_right_eq : splitChild? row23817Orientation.signs box23817_10_gram31_left 0 0 1 2 (94768110133963) true = box23817_10_gram32_right := by decide +kernel

private def box23817_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram32_left.bind (run row23817Orientation.signs 32 0x60a7a0969043436194a064a0a690a076a061a690a076a072a671a641a176a6417621642164b0a176b062635261526052713242514051a641762153214321502171203210))).map Grid.toRows)
private def box23817_10_gram33_run0 : Option (Grid 12) := box23817_10_gram33_run0Rows.map Grid.ofRows
private theorem box23817_10_gram33_run0_eq : (box23817_10_gram32_left.bind (run row23817Orientation.signs 32 0x60a7a0969043436194a064a0a690a076a061a690a076a072a671a641a176a6417621642164b0a176b062635261526052713242514051a641762153214321502171203210)) = box23817_10_gram33_run0 := by decide +kernel

private def box23817_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram33_run0.bind (run row23817Orientation.signs 2 0x60a7a096))).map Grid.toRows)
private def box23817_10_gram33_run32 : Option (Grid 12) := box23817_10_gram33_run32Rows.map Grid.ofRows
private theorem box23817_10_gram33_run32_eq : (box23817_10_gram33_run0.bind (run row23817Orientation.signs 2 0x60a7a096)) = box23817_10_gram33_run32 := by decide +kernel

private theorem box23817_10_gram33_run : box23817_10_gram32_left.bind (run row23817Orientation.signs 34 0x60a7a0969043436194a064a0a690a076a061a690a076a072a671a641a176a6417621642164b0a176b062635261526052713242514051a641762153214321502171203210) = box23817_10_gram33_run32 :=
  run_from_eq row23817Orientation.signs 32 2 0x60a7a0969043436194a064a0a690a076a061a690a076a072a671a641a176a6417621642164b0a176b062635261526052713242514051a641762153214321502171203210 box23817_10_gram33_run0_eq (box23817_10_gram33_run32_eq)

def box23817_10_gram33 : Tree 12 := .close 34 0x60a7a0969043436194a064a0a690a076a061a690a076a072a671a641a176a6417621642164b0a176b062635261526052713242514051a641762153214321502171203210
private theorem box23817_10_gram33_checked : box23817_10_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram33_run (by decide +kernel)

private def box23817_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram32_right.bind (run row23817Orientation.signs 32 0x60a7a697a096a0769785857398639853975390536352605285327532a671867153718271823170317621732153215021213071203210a697a1768573975361527632753271327621732163215321213071203210))).map Grid.toRows)
private def box23817_10_gram34_run0 : Option (Grid 12) := box23817_10_gram34_run0Rows.map Grid.ofRows
private theorem box23817_10_gram34_run0_eq : (box23817_10_gram32_right.bind (run row23817Orientation.signs 32 0x60a7a697a096a0769785857398639853975390536352605285327532a671867153718271823170317621732153215021213071203210a697a1768573975361527632753271327621732163215321213071203210)) = box23817_10_gram34_run0 := by decide +kernel

private def box23817_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram34_run0.bind (run row23817Orientation.signs 10 0x60a7a697a096a076978585739863985397539053))).map Grid.toRows)
private def box23817_10_gram34_run32 : Option (Grid 12) := box23817_10_gram34_run32Rows.map Grid.ofRows
private theorem box23817_10_gram34_run32_eq : (box23817_10_gram34_run0.bind (run row23817Orientation.signs 10 0x60a7a697a096a076978585739863985397539053)) = box23817_10_gram34_run32 := by decide +kernel

private theorem box23817_10_gram34_run : box23817_10_gram32_right.bind (run row23817Orientation.signs 42 0x60a7a697a096a0769785857398639853975390536352605285327532a671867153718271823170317621732153215021213071203210a697a1768573975361527632753271327621732163215321213071203210) = box23817_10_gram34_run32 :=
  run_from_eq row23817Orientation.signs 32 10 0x60a7a697a096a0769785857398639853975390536352605285327532a671867153718271823170317621732153215021213071203210a697a1768573975361527632753271327621732163215321213071203210 box23817_10_gram34_run0_eq (box23817_10_gram34_run32_eq)

def box23817_10_gram34 : Tree 12 := .close 42 0x60a7a697a096a0769785857398639853975390536352605285327532a671867153718271823170317621732153215021213071203210a697a1768573975361527632753271327621732163215321213071203210
private theorem box23817_10_gram34_checked : box23817_10_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram34_run (by decide +kernel)

def box23817_10_gram32 : Tree 12 := .split 0 0x0 1 2 (94768110133963) box23817_10_gram33 box23817_10_gram34
private theorem box23817_10_gram32_checked : box23817_10_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram32_run box23817_10_gram32_left_eq box23817_10_gram32_right_eq box23817_10_gram33_checked box23817_10_gram34_checked

private theorem box23817_10_gram35_run : box23817_10_gram31_right.bind (run row23817Orientation.signs 0 0x0) = box23817_10_gram31_right :=
  run_from_zero row23817Orientation.signs 0 box23817_10_gram31_right

private def box23817_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_right 0 0 1 2 (94768110133963) false).map Grid.toRows)
private def box23817_10_gram35_left : Option (Grid 12) := box23817_10_gram35_leftRows.map Grid.ofRows
private theorem box23817_10_gram35_left_eq : splitChild? row23817Orientation.signs box23817_10_gram31_right 0 0 1 2 (94768110133963) false = box23817_10_gram35_left := by decide +kernel

private def box23817_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram31_right 0 0 1 2 (94768110133963) true).map Grid.toRows)
private def box23817_10_gram35_right : Option (Grid 12) := box23817_10_gram35_rightRows.map Grid.ofRows
private theorem box23817_10_gram35_right_eq : splitChild? row23817Orientation.signs box23817_10_gram31_right 0 0 1 2 (94768110133963) true = box23817_10_gram35_right := by decide +kernel

private def box23817_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram35_left.bind (run row23817Orientation.signs 19 0xa641a176a6414321a1764261a6417621642164b0b06261526052425140515421502171203210))).map Grid.toRows)
private def box23817_10_gram36_run0 : Option (Grid 12) := box23817_10_gram36_run0Rows.map Grid.ofRows
private theorem box23817_10_gram36_run0_eq : (box23817_10_gram35_left.bind (run row23817Orientation.signs 19 0xa641a176a6414321a1764261a6417621642164b0b06261526052425140515421502171203210)) = box23817_10_gram36_run0 := by decide +kernel

private theorem box23817_10_gram36_run : box23817_10_gram35_left.bind (run row23817Orientation.signs 19 0xa641a176a6414321a1764261a6417621642164b0b06261526052425140515421502171203210) = box23817_10_gram36_run0 :=
  box23817_10_gram36_run0_eq

private def box23817_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram36_run0 0 0 0 7 (161993805895998) false).map Grid.toRows)
private def box23817_10_gram36_left : Option (Grid 12) := box23817_10_gram36_leftRows.map Grid.ofRows
private theorem box23817_10_gram36_left_eq : splitChild? row23817Orientation.signs box23817_10_gram36_run0 0 0 0 7 (161993805895998) false = box23817_10_gram36_left := by decide +kernel

private def box23817_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram36_run0 0 0 0 7 (161993805895998) true).map Grid.toRows)
private def box23817_10_gram36_right : Option (Grid 12) := box23817_10_gram36_rightRows.map Grid.ofRows
private theorem box23817_10_gram36_right_eq : splitChild? row23817Orientation.signs box23817_10_gram36_run0 0 0 0 7 (161993805895998) true = box23817_10_gram36_right := by decide +kernel

private def box23817_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram36_left.bind (run row23817Orientation.signs 27 0xa690a640a096a07690434061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076a690a076a07176217120))).map Grid.toRows)
private def box23817_10_gram37_run0 : Option (Grid 12) := box23817_10_gram37_run0Rows.map Grid.ofRows
private theorem box23817_10_gram37_run0_eq : (box23817_10_gram36_left.bind (run row23817Orientation.signs 27 0xa690a640a096a07690434061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076a690a076a07176217120)) = box23817_10_gram37_run0 := by decide +kernel

private theorem box23817_10_gram37_run : box23817_10_gram36_left.bind (run row23817Orientation.signs 27 0xa690a640a096a07690434061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076a690a076a07176217120) = box23817_10_gram37_run0 :=
  box23817_10_gram37_run0_eq

def box23817_10_gram37 : Tree 12 := .close 27 0xa690a640a096a07690434061432194a064a0a690a640a07690434261a061406194a064a0a690a640a176a076a690a076a07176217120
private theorem box23817_10_gram37_checked : box23817_10_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram37_run (by decide +kernel)

private def box23817_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram36_right.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a096a076b064b0839043b382b342827142618061432194a064a0a690a640a0769043813286714261a0614061432194a064a0a690a640a0769043426194a064a0a690a076a690a0768271a07176217120))).map Grid.toRows)
private def box23817_10_gram38_run0 : Option (Grid 12) := box23817_10_gram38_run0Rows.map Grid.ofRows
private theorem box23817_10_gram38_run0_eq : (box23817_10_gram36_right.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a096a076b064b0839043b382b342827142618061432194a064a0a690a640a0769043813286714261a0614061432194a064a0a690a640a0769043426194a064a0a690a076a690a0768271a07176217120)) = box23817_10_gram38_run0 := by decide +kernel

private def box23817_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram38_run0.bind (run row23817Orientation.signs 12 0xba90b960ba40b940a096a076b064b0839043b382b3428271))).map Grid.toRows)
private def box23817_10_gram38_run32 : Option (Grid 12) := box23817_10_gram38_run32Rows.map Grid.ofRows
private theorem box23817_10_gram38_run32_eq : (box23817_10_gram38_run0.bind (run row23817Orientation.signs 12 0xba90b960ba40b940a096a076b064b0839043b382b3428271)) = box23817_10_gram38_run32 := by decide +kernel

private theorem box23817_10_gram38_run : box23817_10_gram36_right.bind (run row23817Orientation.signs 44 0xba90b960ba40b940a096a076b064b0839043b382b342827142618061432194a064a0a690a640a0769043813286714261a0614061432194a064a0a690a640a0769043426194a064a0a690a076a690a0768271a07176217120) = box23817_10_gram38_run32 :=
  run_from_eq row23817Orientation.signs 32 12 0xba90b960ba40b940a096a076b064b0839043b382b342827142618061432194a064a0a690a640a0769043813286714261a0614061432194a064a0a690a640a0769043426194a064a0a690a076a690a0768271a07176217120 box23817_10_gram38_run0_eq (box23817_10_gram38_run32_eq)

def box23817_10_gram38 : Tree 12 := .close 44 0xba90b960ba40b940a096a076b064b0839043b382b342827142618061432194a064a0a690a640a0769043813286714261a0614061432194a064a0a690a640a0769043426194a064a0a690a076a690a0768271a07176217120
private theorem box23817_10_gram38_checked : box23817_10_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram38_run (by decide +kernel)

def box23817_10_gram36 : Tree 12 := .split 19 0xa641a176a6414321a1764261a6417621642164b0b06261526052425140515421502171203210 0 7 (161993805895998) box23817_10_gram37 box23817_10_gram38
private theorem box23817_10_gram36_checked : box23817_10_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram36_run box23817_10_gram36_left_eq box23817_10_gram36_right_eq box23817_10_gram37_checked box23817_10_gram38_checked

private def box23817_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram35_right.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641853182318621762173215321502164b021307120321073859253b06261526052b342b14275328132713282714251853182315421732153215021213071203210))).map Grid.toRows)
private def box23817_10_gram39_run0 : Option (Grid 12) := box23817_10_gram39_run0Rows.map Grid.ofRows
private theorem box23817_10_gram39_run0_eq : (box23817_10_gram35_right.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641853182318621762173215321502164b021307120321073859253b06261526052b342b14275328132713282714251853182315421732153215021213071203210)) = box23817_10_gram39_run0 := by decide +kernel

private def box23817_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram39_run0.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641))).map Grid.toRows)
private def box23817_10_gram39_run32 : Option (Grid 12) := box23817_10_gram39_run32Rows.map Grid.ofRows
private theorem box23817_10_gram39_run32_eq : (box23817_10_gram39_run0.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641)) = box23817_10_gram39_run32 := by decide +kernel

private def box23817_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram39_run32.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061))).map Grid.toRows)
private def box23817_10_gram39_run64 : Option (Grid 12) := box23817_10_gram39_run64Rows.map Grid.ofRows
private theorem box23817_10_gram39_run64_eq : (box23817_10_gram39_run32.bind (run row23817Orientation.signs 32 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061)) = box23817_10_gram39_run64 := by decide +kernel

private def box23817_10_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram39_run64.bind (run row23817Orientation.signs 14 0xa096a076904360524361406164b094a064a0a690a640b098a076a061))).map Grid.toRows)
private def box23817_10_gram39_run96 : Option (Grid 12) := box23817_10_gram39_run96Rows.map Grid.ofRows
private theorem box23817_10_gram39_run96_eq : (box23817_10_gram39_run64.bind (run row23817Orientation.signs 14 0xa096a076904360524361406164b094a064a0a690a640b098a076a061)) = box23817_10_gram39_run96 := by decide +kernel

private theorem box23817_10_gram39_run : box23817_10_gram35_right.bind (run row23817Orientation.signs 110 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641853182318621762173215321502164b021307120321073859253b06261526052b342b14275328132713282714251853182315421732153215021213071203210) = box23817_10_gram39_run96 :=
  run_from_eq row23817Orientation.signs 32 78 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641853182318621762173215321502164b021307120321073859253b06261526052b342b14275328132713282714251853182315421732153215021213071203210 box23817_10_gram39_run0_eq (run_from_eq row23817Orientation.signs 32 46 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641 box23817_10_gram39_run32_eq (run_from_eq row23817Orientation.signs 32 14 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061 box23817_10_gram39_run64_eq (box23817_10_gram39_run96_eq)))

def box23817_10_gram39 : Tree 12 := .close 110 0xa096a076904360524361406164b094a064a0a690a640b098a076a061806140614051903176214321502164b0a690a640213071203210b098a176a076b963986391639853b382b3626352615260528132713286718271b261a0618061a641823190317621852164215321502164b0213071203210a1767385b0839163b362b1629162b06263526152605275328132713286718271406142514051a641853182318621762173215321502164b021307120321073859253b06261526052b342b14275328132713282714251853182315421732153215021213071203210
private theorem box23817_10_gram39_checked : box23817_10_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram39_run (by decide +kernel)

def box23817_10_gram35 : Tree 12 := .split 0 0x0 1 2 (94768110133963) box23817_10_gram36 box23817_10_gram39
private theorem box23817_10_gram35_checked : box23817_10_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram35_run box23817_10_gram35_left_eq box23817_10_gram35_right_eq box23817_10_gram36_checked box23817_10_gram39_checked

def box23817_10_gram31 : Tree 12 := .split 11 0x71324251213032105461426161522130321021303210 0 7 (152822231452243) box23817_10_gram32 box23817_10_gram35
theorem box23817_10_gram31_checked : box23817_10_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram31_run box23817_10_gram31_left_eq box23817_10_gram31_right_eq box23817_10_gram32_checked box23817_10_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

/-! # Gram checks for row 27768 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_6_gram2_run : box27768_6_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_6_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_6_gram1_left

private def box27768_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram1_left 0 0 0 5 (69984104083915) false).map Grid.toRows)
private def box27768_6_gram2_left : Option (Grid 12) := box27768_6_gram2_leftRows.map Grid.ofRows
private theorem box27768_6_gram2_left_eq : splitChild? row27768Orientation.signs box27768_6_gram1_left 0 0 0 5 (69984104083915) false = box27768_6_gram2_left := by decide +kernel

private def box27768_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram1_left 0 0 0 5 (69984104083915) true).map Grid.toRows)
private def box27768_6_gram2_right : Option (Grid 12) := box27768_6_gram2_rightRows.map Grid.ofRows
private theorem box27768_6_gram2_right_eq : splitChild? row27768Orientation.signs box27768_6_gram1_left 0 0 0 5 (69984104083915) true = box27768_6_gram2_right := by decide +kernel

private def box27768_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram2_left.bind (run row27768Orientation.signs 32 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a27182714031732173547154753243514231732153214350425032502150954073207054827392539053764240315021435032502150954073207054905343517521732153215021325021505210))).map Grid.toRows)
private def box27768_6_gram3_run0 : Option (Grid 12) := box27768_6_gram3_run0Rows.map Grid.ofRows
private theorem box27768_6_gram3_run0_eq : (box27768_6_gram2_left.bind (run row27768Orientation.signs 32 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a27182714031732173547154753243514231732153214350425032502150954073207054827392539053764240315021435032502150954073207054905343517521732153215021325021505210)) = box27768_6_gram3_run0 := by decide +kernel

private def box27768_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram3_run0.bind (run row27768Orientation.signs 30 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a271827140317321735471547532))).map Grid.toRows)
private def box27768_6_gram3_run32 : Option (Grid 12) := box27768_6_gram3_run32Rows.map Grid.ofRows
private theorem box27768_6_gram3_run32_eq : (box27768_6_gram3_run0.bind (run row27768Orientation.signs 30 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a271827140317321735471547532)) = box27768_6_gram3_run32 := by decide +kernel

private theorem box27768_6_gram3_run : box27768_6_gram2_left.bind (run row27768Orientation.signs 62 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a27182714031732173547154753243514231732153214350425032502150954073207054827392539053764240315021435032502150954073207054905343517521732153215021325021505210) = box27768_6_gram3_run32 :=
  run_from_eq row27768Orientation.signs 32 30 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a27182714031732173547154753243514231732153214350425032502150954073207054827392539053764240315021435032502150954073207054905343517521732153215021325021505210 box27768_6_gram3_run0_eq (box27768_6_gram3_run32_eq)

private def box27768_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram3_run32 0 0 0 5 (50333302059613) false).map Grid.toRows)
private def box27768_6_gram3_left : Option (Grid 12) := box27768_6_gram3_leftRows.map Grid.ofRows
private theorem box27768_6_gram3_left_eq : splitChild? row27768Orientation.signs box27768_6_gram3_run32 0 0 0 5 (50333302059613) false = box27768_6_gram3_left := by decide +kernel

private def box27768_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram3_run32 0 0 0 5 (50333302059613) true).map Grid.toRows)
private def box27768_6_gram3_right : Option (Grid 12) := box27768_6_gram3_rightRows.map Grid.ofRows
private theorem box27768_6_gram3_right_eq : splitChild? row27768Orientation.signs box27768_6_gram3_run32 0 0 0 5 (50333302059613) true = box27768_6_gram3_right := by decide +kernel

private def box27768_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram3_left.bind (run row27768Orientation.signs 28 0xb296b28686a582a5b285a65482a3b5938593965392538253b59264726372a4526452a3526352a27142518521732153213250215095405210))).map Grid.toRows)
private def box27768_6_gram4_run0 : Option (Grid 12) := box27768_6_gram4_run0Rows.map Grid.ofRows
private theorem box27768_6_gram4_run0_eq : (box27768_6_gram3_left.bind (run row27768Orientation.signs 28 0xb296b28686a582a5b285a65482a3b5938593965392538253b59264726372a4526452a3526352a27142518521732153213250215095405210)) = box27768_6_gram4_run0 := by decide +kernel

private theorem box27768_6_gram4_run : box27768_6_gram3_left.bind (run row27768Orientation.signs 28 0xb296b28686a582a5b285a65482a3b5938593965392538253b59264726372a4526452a3526352a27142518521732153213250215095405210) = box27768_6_gram4_run0 :=
  box27768_6_gram4_run0_eq

def box27768_6_gram4 : Tree 12 := .close 28 0xb296b28686a582a5b285a65482a3b5938593965392538253b59264726372a4526452a3526352a27142518521732153213250215095405210
private theorem box27768_6_gram4_checked : box27768_6_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram4_run (by decide +kernel)

private def box27768_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram3_right.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b26497547154705485938193a98392539053b49263726072a952a352635260529832753287a1a27140514231a32173215321965043509250325091502150964095407520))).map Grid.toRows)
private def box27768_6_gram5_run0 : Option (Grid 12) := box27768_6_gram5_run0Rows.map Grid.ofRows
private theorem box27768_6_gram5_run0_eq : (box27768_6_gram3_right.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b26497547154705485938193a98392539053b49263726072a952a352635260529832753287a1a27140514231a32173215321965043509250325091502150964095407520)) = box27768_6_gram5_run0 := by decide +kernel

private def box27768_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram5_run0.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b2649754))).map Grid.toRows)
private def box27768_6_gram5_run32 : Option (Grid 12) := box27768_6_gram5_run32Rows.map Grid.ofRows
private theorem box27768_6_gram5_run32_eq : (box27768_6_gram5_run0.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b2649754)) = box27768_6_gram5_run32 := by decide +kernel

private def box27768_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram5_run32.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054))).map Grid.toRows)
private def box27768_6_gram5_run64 : Option (Grid 12) := box27768_6_gram5_run64Rows.map Grid.ofRows
private theorem box27768_6_gram5_run64_eq : (box27768_6_gram5_run32.bind (run row27768Orientation.signs 32 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054)) = box27768_6_gram5_run64 := by decide +kernel

private def box27768_6_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram5_run64.bind (run row27768Orientation.signs 10 0x84908460984086b980b960b996b898b6847698a5))).map Grid.toRows)
private def box27768_6_gram5_run96 : Option (Grid 12) := box27768_6_gram5_run96Rows.map Grid.ofRows
private theorem box27768_6_gram5_run96_eq : (box27768_6_gram5_run64.bind (run row27768Orientation.signs 10 0x84908460984086b980b960b996b898b6847698a5)) = box27768_6_gram5_run96 := by decide +kernel

private theorem box27768_6_gram5_run : box27768_6_gram3_right.bind (run row27768Orientation.signs 106 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b26497547154705485938193a98392539053b49263726072a952a352635260529832753287a1a27140514231a32173215321965043509250325091502150964095407520) = box27768_6_gram5_run96 :=
  run_from_eq row27768Orientation.signs 32 74 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b26497547154705485938193a98392539053b49263726072a952a352635260529832753287a1a27140514231a32173215321965043509250325091502150964095407520 box27768_6_gram5_run0_eq (run_from_eq row27768Orientation.signs 32 42 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b2649754 box27768_6_gram5_run32_eq (run_from_eq row27768Orientation.signs 32 10 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054 box27768_6_gram5_run64_eq (box27768_6_gram5_run96_eq)))

def box27768_6_gram5 : Tree 12 := .close 106 0x84908460984086b980b960b996b898b6847698a5b06596b4b084b5938593a983b083867363726072b362a952a35276328432803287a1a27182717321b4909650954086b982b996b8b3a8638798a5736471547054859384938193a983b08386739253905363726072b062a952a352983276327532803287a1a27182717321915096409540752086b982b9b3a898a57094b26497547154705485938193a98392539053b49263726072a952a352635260529832753287a1a27140514231a32173215321965043509250325091502150964095407520
private theorem box27768_6_gram5_checked : box27768_6_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram5_run (by decide +kernel)

def box27768_6_gram3 : Tree 12 := .split 62 0x82a57094b2649754715470548593a98392539053607260427532a271a32173219540735471547054905398327532a27182714031732173547154753243514231732153214350425032502150954073207054827392539053764240315021435032502150954073207054905343517521732153215021325021505210 0 5 (50333302059613) box27768_6_gram4 box27768_6_gram5
private theorem box27768_6_gram3_checked : box27768_6_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram3_run box27768_6_gram3_left_eq box27768_6_gram3_right_eq box27768_6_gram4_checked box27768_6_gram5_checked

private theorem box27768_6_gram6_run : box27768_6_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_6_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_6_gram2_right

private def box27768_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram2_right 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27768_6_gram6_left : Option (Grid 12) := box27768_6_gram6_leftRows.map Grid.ofRows
private theorem box27768_6_gram6_left_eq : splitChild? row27768Orientation.signs box27768_6_gram2_right 0 0 1 2 (52976690162841) false = box27768_6_gram6_left := by decide +kernel

private def box27768_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram2_right 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27768_6_gram6_right : Option (Grid 12) := box27768_6_gram6_rightRows.map Grid.ofRows
private theorem box27768_6_gram6_right_eq : splitChild? row27768Orientation.signs box27768_6_gram2_right 0 0 1 2 (52976690162841) true = box27768_6_gram6_right := by decide +kernel

private def box27768_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a2714051502132505210))).map Grid.toRows)
private def box27768_6_gram7_run0 : Option (Grid 12) := box27768_6_gram7_run0Rows.map Grid.ofRows
private theorem box27768_6_gram7_run0_eq : (box27768_6_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a2714051502132505210)) = box27768_6_gram7_run0 := by decide +kernel

private theorem box27768_6_gram7_run : box27768_6_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a2714051502132505210) = box27768_6_gram7_run0 :=
  box27768_6_gram7_run0_eq

private def box27768_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram7_run0 0 0 0 5 (93691765749706) false).map Grid.toRows)
private def box27768_6_gram7_left : Option (Grid 12) := box27768_6_gram7_leftRows.map Grid.ofRows
private theorem box27768_6_gram7_left_eq : splitChild? row27768Orientation.signs box27768_6_gram7_run0 0 0 0 5 (93691765749706) false = box27768_6_gram7_left := by decide +kernel

private def box27768_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram7_run0 0 0 0 5 (93691765749706) true).map Grid.toRows)
private def box27768_6_gram7_right : Option (Grid 12) := box27768_6_gram7_rightRows.map Grid.ofRows
private theorem box27768_6_gram7_right_eq : splitChild? row27768Orientation.signs box27768_6_gram7_run0 0 0 0 5 (93691765749706) true = box27768_6_gram7_right := by decide +kernel

private def box27768_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram7_left.bind (run row27768Orientation.signs 26 0x85a2a27182b686a5b26471548593a6536372a352a15276429832753282a1a27142517521a3217321532192503250215095405210))).map Grid.toRows)
private def box27768_6_gram8_run0 : Option (Grid 12) := box27768_6_gram8_run0Rows.map Grid.ofRows
private theorem box27768_6_gram8_run0_eq : (box27768_6_gram7_left.bind (run row27768Orientation.signs 26 0x85a2a27182b686a5b26471548593a6536372a352a15276429832753282a1a27142517521a3217321532192503250215095405210)) = box27768_6_gram8_run0 := by decide +kernel

private theorem box27768_6_gram8_run : box27768_6_gram7_left.bind (run row27768Orientation.signs 26 0x85a2a27182b686a5b26471548593a6536372a352a15276429832753282a1a27142517521a3217321532192503250215095405210) = box27768_6_gram8_run0 :=
  box27768_6_gram8_run0_eq

def box27768_6_gram8 : Tree 12 := .close 26 0x85a2a27182b686a5b26471548593a6536372a352a15276429832753282a1a27142517521a3217321532192503250215095405210
private theorem box27768_6_gram8_checked : box27768_6_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram8_run (by decide +kernel)

private def box27768_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram7_right.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_6_gram9_run0 : Option (Grid 12) := box27768_6_gram9_run0Rows.map Grid.ofRows
private theorem box27768_6_gram9_run0_eq : (box27768_6_gram7_right.bind (run row27768Orientation.signs 1 0x4051)) = box27768_6_gram9_run0 := by decide +kernel

private theorem box27768_6_gram9_run : box27768_6_gram7_right.bind (run row27768Orientation.signs 1 0x4051) = box27768_6_gram9_run0 :=
  box27768_6_gram9_run0_eq

private def box27768_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram9_run0 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27768_6_gram9_left : Option (Grid 12) := box27768_6_gram9_leftRows.map Grid.ofRows
private theorem box27768_6_gram9_left_eq : splitChild? row27768Orientation.signs box27768_6_gram9_run0 0 0 1 2 (36520399124409) false = box27768_6_gram9_left := by decide +kernel

private def box27768_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram9_run0 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27768_6_gram9_right : Option (Grid 12) := box27768_6_gram9_rightRows.map Grid.ofRows
private theorem box27768_6_gram9_right_eq : splitChild? row27768Orientation.signs box27768_6_gram9_run0 0 0 1 2 (36520399124409) true = box27768_6_gram9_right := by decide +kernel

private def box27768_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_6_gram10_run0 : Option (Grid 12) := box27768_6_gram10_run0Rows.map Grid.ofRows
private theorem box27768_6_gram10_run0_eq : (box27768_6_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_6_gram10_run0 := by decide +kernel

private theorem box27768_6_gram10_run : box27768_6_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_6_gram10_run0 :=
  box27768_6_gram10_run0_eq

def box27768_6_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27768_6_gram10_checked : box27768_6_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram10_run (by decide +kernel)

private def box27768_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram9_right.bind (run row27768Orientation.signs 13 0xa983905363729832b264925382a1a2714251a321732153213210))).map Grid.toRows)
private def box27768_6_gram11_run0 : Option (Grid 12) := box27768_6_gram11_run0Rows.map Grid.ofRows
private theorem box27768_6_gram11_run0_eq : (box27768_6_gram9_right.bind (run row27768Orientation.signs 13 0xa983905363729832b264925382a1a2714251a321732153213210)) = box27768_6_gram11_run0 := by decide +kernel

private theorem box27768_6_gram11_run : box27768_6_gram9_right.bind (run row27768Orientation.signs 13 0xa983905363729832b264925382a1a2714251a321732153213210) = box27768_6_gram11_run0 :=
  box27768_6_gram11_run0_eq

private def box27768_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram11_run0 0 0 0 5 (104569573317332) false).map Grid.toRows)
private def box27768_6_gram11_left : Option (Grid 12) := box27768_6_gram11_leftRows.map Grid.ofRows
private theorem box27768_6_gram11_left_eq : splitChild? row27768Orientation.signs box27768_6_gram11_run0 0 0 0 5 (104569573317332) false = box27768_6_gram11_left := by decide +kernel

private def box27768_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram11_run0 0 0 0 5 (104569573317332) true).map Grid.toRows)
private def box27768_6_gram11_right : Option (Grid 12) := box27768_6_gram11_rightRows.map Grid.ofRows
private theorem box27768_6_gram11_right_eq : splitChild? row27768Orientation.signs box27768_6_gram11_run0 0 0 0 5 (104569573317332) true = box27768_6_gram11_right := by decide +kernel

private def box27768_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram11_left.bind (run row27768Orientation.signs 32 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271a6218521a02170214350915096409540b264915471546154a9839253905364726072a352a15261526052704275327032425140517521a3215321325095405210))).map Grid.toRows)
private def box27768_6_gram12_run0 : Option (Grid 12) := box27768_6_gram12_run0Rows.map Grid.ofRows
private theorem box27768_6_gram12_run0_eq : (box27768_6_gram11_left.bind (run row27768Orientation.signs 32 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271a6218521a02170214350915096409540b264915471546154a9839253905364726072a352a15261526052704275327032425140517521a3215321325095405210)) = box27768_6_gram12_run0 := by decide +kernel

private def box27768_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram12_run0.bind (run row27768Orientation.signs 29 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271))).map Grid.toRows)
private def box27768_6_gram12_run32 : Option (Grid 12) := box27768_6_gram12_run32Rows.map Grid.ofRows
private theorem box27768_6_gram12_run32_eq : (box27768_6_gram12_run0.bind (run row27768Orientation.signs 29 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271)) = box27768_6_gram12_run32 := by decide +kernel

private theorem box27768_6_gram12_run : box27768_6_gram11_left.bind (run row27768Orientation.signs 61 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271a6218521a02170214350915096409540b264915471546154a9839253905364726072a352a15261526052704275327032425140517521a3215321325095405210) = box27768_6_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 29 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271a6218521a02170214350915096409540b264915471546154a9839253905364726072a352a15261526052704275327032425140517521a3215321325095405210 box27768_6_gram12_run0_eq (box27768_6_gram12_run32_eq)

def box27768_6_gram12 : Tree 12 := .close 61 0xb463b362b432b281b490b4506350b150b14063b996b8b5a8b3a8b0a898b682b686a5a09585938193ba926072b062a952a3528052983282a1a271a6218521a02170214350915096409540b264915471546154a9839253905364726072a352a15261526052704275327032425140517521a3215321325095405210
private theorem box27768_6_gram12_checked : box27768_6_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram12_run (by decide +kernel)

private def box27768_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram11_right.bind (run row27768Orientation.signs 16 0x82b6915486409540905380219540634084939053605284324051435091505310))).map Grid.toRows)
private def box27768_6_gram13_run0 : Option (Grid 12) := box27768_6_gram13_run0Rows.map Grid.ofRows
private theorem box27768_6_gram13_run0_eq : (box27768_6_gram11_right.bind (run row27768Orientation.signs 16 0x82b6915486409540905380219540634084939053605284324051435091505310)) = box27768_6_gram13_run0 := by decide +kernel

private theorem box27768_6_gram13_run : box27768_6_gram11_right.bind (run row27768Orientation.signs 16 0x82b6915486409540905380219540634084939053605284324051435091505310) = box27768_6_gram13_run0 :=
  box27768_6_gram13_run0_eq

private def box27768_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram13_run0 0 0 1 2 (44748544643625) false).map Grid.toRows)
private def box27768_6_gram13_left : Option (Grid 12) := box27768_6_gram13_leftRows.map Grid.ofRows
private theorem box27768_6_gram13_left_eq : splitChild? row27768Orientation.signs box27768_6_gram13_run0 0 0 1 2 (44748544643625) false = box27768_6_gram13_left := by decide +kernel

private def box27768_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram13_run0 0 0 1 2 (44748544643625) true).map Grid.toRows)
private def box27768_6_gram13_right : Option (Grid 12) := box27768_6_gram13_rightRows.map Grid.ofRows
private theorem box27768_6_gram13_right_eq : splitChild? row27768Orientation.signs box27768_6_gram13_run0 0 0 1 2 (44748544643625) true = box27768_6_gram13_right := by decide +kernel

private def box27768_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram13_left.bind (run row27768Orientation.signs 32 0xb153b182b162b532813282a1b281a2718271b3a882b6b26471546154b193ba926472b162a952a15261527532a2714251923186217521a3217321612052103210))).map Grid.toRows)
private def box27768_6_gram14_run0 : Option (Grid 12) := box27768_6_gram14_run0Rows.map Grid.ofRows
private theorem box27768_6_gram14_run0_eq : (box27768_6_gram13_left.bind (run row27768Orientation.signs 32 0xb153b182b162b532813282a1b281a2718271b3a882b6b26471546154b193ba926472b162a952a15261527532a2714251923186217521a3217321612052103210)) = box27768_6_gram14_run0 := by decide +kernel

private theorem box27768_6_gram14_run : box27768_6_gram13_left.bind (run row27768Orientation.signs 32 0xb153b182b162b532813282a1b281a2718271b3a882b6b26471546154b193ba926472b162a952a15261527532a2714251923186217521a3217321612052103210) = box27768_6_gram14_run0 :=
  box27768_6_gram14_run0_eq

def box27768_6_gram14 : Tree 12 := .close 32 0xb153b182b162b532813282a1b281a2718271b3a882b6b26471546154b193ba926472b162a952a15261527532a2714251923186217521a3217321612052103210
private theorem box27768_6_gram14_checked : box27768_6_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram14_run (by decide +kernel)

private def box27768_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram13_right.bind (run row27768Orientation.signs 32 0xb084b064b4838453805385a28472b36287a182a1b281a271b4908490435098b682b686a5b26471548593a6539653b4926472b162b062635261526052753242519231a32173215321964052103210))).map Grid.toRows)
private def box27768_6_gram15_run0 : Option (Grid 12) := box27768_6_gram15_run0Rows.map Grid.ofRows
private theorem box27768_6_gram15_run0_eq : (box27768_6_gram13_right.bind (run row27768Orientation.signs 32 0xb084b064b4838453805385a28472b36287a182a1b281a271b4908490435098b682b686a5b26471548593a6539653b4926472b162b062635261526052753242519231a32173215321964052103210)) = box27768_6_gram15_run0 := by decide +kernel

private def box27768_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram15_run0.bind (run row27768Orientation.signs 7 0xb084b064b4838453805385a28472))).map Grid.toRows)
private def box27768_6_gram15_run32 : Option (Grid 12) := box27768_6_gram15_run32Rows.map Grid.ofRows
private theorem box27768_6_gram15_run32_eq : (box27768_6_gram15_run0.bind (run row27768Orientation.signs 7 0xb084b064b4838453805385a28472)) = box27768_6_gram15_run32 := by decide +kernel

private theorem box27768_6_gram15_run : box27768_6_gram13_right.bind (run row27768Orientation.signs 39 0xb084b064b4838453805385a28472b36287a182a1b281a271b4908490435098b682b686a5b26471548593a6539653b4926472b162b062635261526052753242519231a32173215321964052103210) = box27768_6_gram15_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0xb084b064b4838453805385a28472b36287a182a1b281a271b4908490435098b682b686a5b26471548593a6539653b4926472b162b062635261526052753242519231a32173215321964052103210 box27768_6_gram15_run0_eq (box27768_6_gram15_run32_eq)

def box27768_6_gram15 : Tree 12 := .close 39 0xb084b064b4838453805385a28472b36287a182a1b281a271b4908490435098b682b686a5b26471548593a6539653b4926472b162b062635261526052753242519231a32173215321964052103210
private theorem box27768_6_gram15_checked : box27768_6_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram15_run (by decide +kernel)

def box27768_6_gram13 : Tree 12 := .split 16 0x82b6915486409540905380219540634084939053605284324051435091505310 1 2 (44748544643625) box27768_6_gram14 box27768_6_gram15
private theorem box27768_6_gram13_checked : box27768_6_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram13_run box27768_6_gram13_left_eq box27768_6_gram13_right_eq box27768_6_gram14_checked box27768_6_gram15_checked

def box27768_6_gram11 : Tree 12 := .split 13 0xa983905363729832b264925382a1a2714251a321732153213210 0 5 (104569573317332) box27768_6_gram12 box27768_6_gram13
private theorem box27768_6_gram11_checked : box27768_6_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram11_run box27768_6_gram11_left_eq box27768_6_gram11_right_eq box27768_6_gram12_checked box27768_6_gram13_checked

def box27768_6_gram9 : Tree 12 := .split 1 0x4051 1 2 (36520399124409) box27768_6_gram10 box27768_6_gram11
private theorem box27768_6_gram9_checked : box27768_6_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram9_run box27768_6_gram9_left_eq box27768_6_gram9_right_eq box27768_6_gram10_checked box27768_6_gram11_checked

def box27768_6_gram7 : Tree 12 := .split 7 0x82a773a2a2714051502132505210 0 5 (93691765749706) box27768_6_gram8 box27768_6_gram9
private theorem box27768_6_gram7_checked : box27768_6_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram7_run box27768_6_gram7_left_eq box27768_6_gram7_right_eq box27768_6_gram8_checked box27768_6_gram9_checked

private def box27768_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram6_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27768_6_gram16_run0 : Option (Grid 12) := box27768_6_gram16_run0Rows.map Grid.ofRows
private theorem box27768_6_gram16_run0_eq : (box27768_6_gram6_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_6_gram16_run0 := by decide +kernel

private theorem box27768_6_gram16_run : box27768_6_gram6_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_6_gram16_run0 :=
  box27768_6_gram16_run0_eq

private def box27768_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram16_run0 0 0 0 5 (92715742484436) false).map Grid.toRows)
private def box27768_6_gram16_left : Option (Grid 12) := box27768_6_gram16_leftRows.map Grid.ofRows
private theorem box27768_6_gram16_left_eq : splitChild? row27768Orientation.signs box27768_6_gram16_run0 0 0 0 5 (92715742484436) false = box27768_6_gram16_left := by decide +kernel

private def box27768_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram16_run0 0 0 0 5 (92715742484436) true).map Grid.toRows)
private def box27768_6_gram16_right : Option (Grid 12) := box27768_6_gram16_rightRows.map Grid.ofRows
private theorem box27768_6_gram16_right_eq : splitChild? row27768Orientation.signs box27768_6_gram16_run0 0 0 0 5 (92715742484436) true = box27768_6_gram16_right := by decide +kernel

private def box27768_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram16_left.bind (run row27768Orientation.signs 11 0x954091549053954090539540b2644051423143505310))).map Grid.toRows)
private def box27768_6_gram17_run0 : Option (Grid 12) := box27768_6_gram17_run0Rows.map Grid.ofRows
private theorem box27768_6_gram17_run0_eq : (box27768_6_gram16_left.bind (run row27768Orientation.signs 11 0x954091549053954090539540b2644051423143505310)) = box27768_6_gram17_run0 := by decide +kernel

private theorem box27768_6_gram17_run : box27768_6_gram16_left.bind (run row27768Orientation.signs 11 0x954091549053954090539540b2644051423143505310) = box27768_6_gram17_run0 :=
  box27768_6_gram17_run0_eq

private def box27768_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram17_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27768_6_gram17_left : Option (Grid 12) := box27768_6_gram17_leftRows.map Grid.ofRows
private theorem box27768_6_gram17_left_eq : splitChild? row27768Orientation.signs box27768_6_gram17_run0 0 0 1 2 (69432981201273) false = box27768_6_gram17_left := by decide +kernel

private def box27768_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram17_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27768_6_gram17_right : Option (Grid 12) := box27768_6_gram17_rightRows.map Grid.ofRows
private theorem box27768_6_gram17_right_eq : splitChild? row27768Orientation.signs box27768_6_gram17_run0 0 0 1 2 (69432981201273) true = box27768_6_gram17_right := by decide +kernel

private def box27768_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram17_left.bind (run row27768Orientation.signs 32 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b99154715484938193a9839253905360729832753282a1a3217321a0217021435091509540b2647054b59382739253905373a264726042a2714251423175217321532152103210))).map Grid.toRows)
private def box27768_6_gram18_run0 : Option (Grid 12) := box27768_6_gram18_run0Rows.map Grid.ofRows
private theorem box27768_6_gram18_run0_eq : (box27768_6_gram17_left.bind (run row27768Orientation.signs 32 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b99154715484938193a9839253905360729832753282a1a3217321a0217021435091509540b2647054b59382739253905373a264726042a2714251423175217321532152103210)) = box27768_6_gram18_run0 := by decide +kernel

private def box27768_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram18_run0.bind (run row27768Orientation.signs 32 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b9915471548493))).map Grid.toRows)
private def box27768_6_gram18_run32 : Option (Grid 12) := box27768_6_gram18_run32Rows.map Grid.ofRows
private theorem box27768_6_gram18_run32_eq : (box27768_6_gram18_run0.bind (run row27768Orientation.signs 32 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b9915471548493)) = box27768_6_gram18_run32 := by decide +kernel

private def box27768_6_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram18_run32.bind (run row27768Orientation.signs 19 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1))).map Grid.toRows)
private def box27768_6_gram18_run64 : Option (Grid 12) := box27768_6_gram18_run64Rows.map Grid.ofRows
private theorem box27768_6_gram18_run64_eq : (box27768_6_gram18_run32.bind (run row27768Orientation.signs 19 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1)) = box27768_6_gram18_run64 := by decide +kernel

private theorem box27768_6_gram18_run : box27768_6_gram17_left.bind (run row27768Orientation.signs 83 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b99154715484938193a9839253905360729832753282a1a3217321a0217021435091509540b2647054b59382739253905373a264726042a2714251423175217321532152103210) = box27768_6_gram18_run64 :=
  run_from_eq row27768Orientation.signs 32 51 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b99154715484938193a9839253905360729832753282a1a3217321a0217021435091509540b2647054b59382739253905373a264726042a2714251423175217321532152103210 box27768_6_gram18_run0_eq (run_from_eq row27768Orientation.signs 32 19 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b9915471548493 box27768_6_gram18_run32_eq (box27768_6_gram18_run64_eq))

def box27768_6_gram18 : Tree 12 := .close 83 0xb084b064805385a28472b490849082b6b285b0848593b2536072b0629832b5328432803287a1a27182717021b490864086b982b9b3a8b0a8a09571548193ba92b4926072b062a952a352983275328432803287a182a1a27173217021964082b99154715484938193a9839253905360729832753282a1a3217321a0217021435091509540b2647054b59382739253905373a264726042a2714251423175217321532152103210
private theorem box27768_6_gram18_checked : box27768_6_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram18_run (by decide +kernel)

private def box27768_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram17_right.bind (run row27768Orientation.signs 32 0x82b98193983287a182718193983287a182718193983287a1827191547154819392536372983275328271a3217321915095409253905373a2764282a1a271a351a2518231532152103210))).map Grid.toRows)
private def box27768_6_gram19_run0 : Option (Grid 12) := box27768_6_gram19_run0Rows.map Grid.ofRows
private theorem box27768_6_gram19_run0_eq : (box27768_6_gram17_right.bind (run row27768Orientation.signs 32 0x82b98193983287a182718193983287a182718193983287a1827191547154819392536372983275328271a3217321915095409253905373a2764282a1a271a351a2518231532152103210)) = box27768_6_gram19_run0 := by decide +kernel

private def box27768_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram19_run0.bind (run row27768Orientation.signs 5 0x82b98193983287a18271))).map Grid.toRows)
private def box27768_6_gram19_run32 : Option (Grid 12) := box27768_6_gram19_run32Rows.map Grid.ofRows
private theorem box27768_6_gram19_run32_eq : (box27768_6_gram19_run0.bind (run row27768Orientation.signs 5 0x82b98193983287a18271)) = box27768_6_gram19_run32 := by decide +kernel

private theorem box27768_6_gram19_run : box27768_6_gram17_right.bind (run row27768Orientation.signs 37 0x82b98193983287a182718193983287a182718193983287a1827191547154819392536372983275328271a3217321915095409253905373a2764282a1a271a351a2518231532152103210) = box27768_6_gram19_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x82b98193983287a182718193983287a182718193983287a1827191547154819392536372983275328271a3217321915095409253905373a2764282a1a271a351a2518231532152103210 box27768_6_gram19_run0_eq (box27768_6_gram19_run32_eq)

private def box27768_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram19_run32 0 0 0 5 (81349923284175) false).map Grid.toRows)
private def box27768_6_gram19_left : Option (Grid 12) := box27768_6_gram19_leftRows.map Grid.ofRows
private theorem box27768_6_gram19_left_eq : splitChild? row27768Orientation.signs box27768_6_gram19_run32 0 0 0 5 (81349923284175) false = box27768_6_gram19_left := by decide +kernel

private def box27768_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram19_run32 0 0 0 5 (81349923284175) true).map Grid.toRows)
private def box27768_6_gram19_right : Option (Grid 12) := box27768_6_gram19_rightRows.map Grid.ofRows
private theorem box27768_6_gram19_right_eq : splitChild? row27768Orientation.signs box27768_6_gram19_run32 0 0 0 5 (81349923284175) true = box27768_6_gram19_right := by decide +kernel

private def box27768_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram19_left.bind (run row27768Orientation.signs 32 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b0838673b49263726072b062983276327532803287a18271732196506350925091509540b26471547054819390536352605275324051423143509150954053105210))).map Grid.toRows)
private def box27768_6_gram20_run0 : Option (Grid 12) := box27768_6_gram20_run0Rows.map Grid.ofRows
private theorem box27768_6_gram20_run0_eq : (box27768_6_gram19_left.bind (run row27768Orientation.signs 32 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b0838673b49263726072b062983276327532803287a18271732196506350925091509540b26471547054819390536352605275324051423143509150954053105210)) = box27768_6_gram20_run0 := by decide +kernel

private def box27768_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram20_run0.bind (run row27768Orientation.signs 18 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b083))).map Grid.toRows)
private def box27768_6_gram20_run32 : Option (Grid 12) := box27768_6_gram20_run32Rows.map Grid.ofRows
private theorem box27768_6_gram20_run32_eq : (box27768_6_gram20_run0.bind (run row27768Orientation.signs 18 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b083)) = box27768_6_gram20_run32 := by decide +kernel

private theorem box27768_6_gram20_run : box27768_6_gram19_left.bind (run row27768Orientation.signs 50 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b0838673b49263726072b062983276327532803287a18271732196506350925091509540b26471547054819390536352605275324051423143509150954053105210) = box27768_6_gram20_run32 :=
  run_from_eq row27768Orientation.signs 32 18 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b0838673b49263726072b062983276327532803287a18271732196506350925091509540b26471547054819390536352605275324051423143509150954053105210 box27768_6_gram20_run0_eq (box27768_6_gram20_run32_eq)

def box27768_6_gram20 : Tree 12 := .close 50 0x82b6b2838673b362b342763287a182717321b490635086b982b996b8638771548193b0838673b49263726072b062983276327532803287a18271732196506350925091509540b26471547054819390536352605275324051423143509150954053105210
private theorem box27768_6_gram20_checked : box27768_6_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram20_run (by decide +kernel)

private def box27768_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram19_right.bind (run row27768Orientation.signs 32 0xb084b0648493b083b342843280328271b490645082b686a5b264715485938193b083a6539053b0626352605260427532803287a1827142514051423143509150954053105210))).map Grid.toRows)
private def box27768_6_gram21_run0 : Option (Grid 12) := box27768_6_gram21_run0Rows.map Grid.ofRows
private theorem box27768_6_gram21_run0_eq : (box27768_6_gram19_right.bind (run row27768Orientation.signs 32 0xb084b0648493b083b342843280328271b490645082b686a5b264715485938193b083a6539053b0626352605260427532803287a1827142514051423143509150954053105210)) = box27768_6_gram21_run0 := by decide +kernel

private def box27768_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram21_run0.bind (run row27768Orientation.signs 3 0xb084b0648493))).map Grid.toRows)
private def box27768_6_gram21_run32 : Option (Grid 12) := box27768_6_gram21_run32Rows.map Grid.ofRows
private theorem box27768_6_gram21_run32_eq : (box27768_6_gram21_run0.bind (run row27768Orientation.signs 3 0xb084b0648493)) = box27768_6_gram21_run32 := by decide +kernel

private theorem box27768_6_gram21_run : box27768_6_gram19_right.bind (run row27768Orientation.signs 35 0xb084b0648493b083b342843280328271b490645082b686a5b264715485938193b083a6539053b0626352605260427532803287a1827142514051423143509150954053105210) = box27768_6_gram21_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0xb084b0648493b083b342843280328271b490645082b686a5b264715485938193b083a6539053b0626352605260427532803287a1827142514051423143509150954053105210 box27768_6_gram21_run0_eq (box27768_6_gram21_run32_eq)

def box27768_6_gram21 : Tree 12 := .close 35 0xb084b0648493b083b342843280328271b490645082b686a5b264715485938193b083a6539053b0626352605260427532803287a1827142514051423143509150954053105210
private theorem box27768_6_gram21_checked : box27768_6_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram21_run (by decide +kernel)

def box27768_6_gram19 : Tree 12 := .split 37 0x82b98193983287a182718193983287a182718193983287a1827191547154819392536372983275328271a3217321915095409253905373a2764282a1a271a351a2518231532152103210 0 5 (81349923284175) box27768_6_gram20 box27768_6_gram21
private theorem box27768_6_gram19_checked : box27768_6_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram19_run box27768_6_gram19_left_eq box27768_6_gram19_right_eq box27768_6_gram20_checked box27768_6_gram21_checked

def box27768_6_gram17 : Tree 12 := .split 11 0x954091549053954090539540b2644051423143505310 1 2 (69432981201273) box27768_6_gram18 box27768_6_gram19
private theorem box27768_6_gram17_checked : box27768_6_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram17_run box27768_6_gram17_left_eq box27768_6_gram17_right_eq box27768_6_gram18_checked box27768_6_gram19_checked

private def box27768_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210))).map Grid.toRows)
private def box27768_6_gram22_run0 : Option (Grid 12) := box27768_6_gram22_run0Rows.map Grid.ofRows
private theorem box27768_6_gram22_run0_eq : (box27768_6_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210)) = box27768_6_gram22_run0 := by decide +kernel

private theorem box27768_6_gram22_run : box27768_6_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210) = box27768_6_gram22_run0 :=
  box27768_6_gram22_run0_eq

private def box27768_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram22_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27768_6_gram22_left : Option (Grid 12) := box27768_6_gram22_leftRows.map Grid.ofRows
private theorem box27768_6_gram22_left_eq : splitChild? row27768Orientation.signs box27768_6_gram22_run0 0 0 1 2 (69432981201273) false = box27768_6_gram22_left := by decide +kernel

private def box27768_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram22_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27768_6_gram22_right : Option (Grid 12) := box27768_6_gram22_rightRows.map Grid.ofRows
private theorem box27768_6_gram22_right_eq : splitChild? row27768Orientation.signs box27768_6_gram22_run0 0 0 1 2 (69432981201273) true = box27768_6_gram22_right := by decide +kernel

private def box27768_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram22_left.bind (run row27768Orientation.signs 13 0x90539832a321954092539053637282a1a2717321532152103210))).map Grid.toRows)
private def box27768_6_gram23_run0 : Option (Grid 12) := box27768_6_gram23_run0Rows.map Grid.ofRows
private theorem box27768_6_gram23_run0_eq : (box27768_6_gram22_left.bind (run row27768Orientation.signs 13 0x90539832a321954092539053637282a1a2717321532152103210)) = box27768_6_gram23_run0 := by decide +kernel

private theorem box27768_6_gram23_run : box27768_6_gram22_left.bind (run row27768Orientation.signs 13 0x90539832a321954092539053637282a1a2717321532152103210) = box27768_6_gram23_run0 :=
  box27768_6_gram23_run0_eq

private def box27768_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram23_run0 0 0 0 5 (104081561684697) false).map Grid.toRows)
private def box27768_6_gram23_left : Option (Grid 12) := box27768_6_gram23_leftRows.map Grid.ofRows
private theorem box27768_6_gram23_left_eq : splitChild? row27768Orientation.signs box27768_6_gram23_run0 0 0 0 5 (104081561684697) false = box27768_6_gram23_left := by decide +kernel

private def box27768_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram23_run0 0 0 0 5 (104081561684697) true).map Grid.toRows)
private def box27768_6_gram23_right : Option (Grid 12) := box27768_6_gram23_rightRows.map Grid.ofRows
private theorem box27768_6_gram23_right_eq : splitChild? row27768Orientation.signs box27768_6_gram23_run0 0 0 0 5 (104081561684697) true = box27768_6_gram23_right := by decide +kernel

private def box27768_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram23_left.bind (run row27768Orientation.signs 32 0x86b996b898b686a58593983282a196509250954086b996b898b686a58593819390539832a6219650925091509640954091309053615260524051954053105210))).map Grid.toRows)
private def box27768_6_gram24_run0 : Option (Grid 12) := box27768_6_gram24_run0Rows.map Grid.ofRows
private theorem box27768_6_gram24_run0_eq : (box27768_6_gram23_left.bind (run row27768Orientation.signs 32 0x86b996b898b686a58593983282a196509250954086b996b898b686a58593819390539832a6219650925091509640954091309053615260524051954053105210)) = box27768_6_gram24_run0 := by decide +kernel

private theorem box27768_6_gram24_run : box27768_6_gram23_left.bind (run row27768Orientation.signs 32 0x86b996b898b686a58593983282a196509250954086b996b898b686a58593819390539832a6219650925091509640954091309053615260524051954053105210) = box27768_6_gram24_run0 :=
  box27768_6_gram24_run0_eq

def box27768_6_gram24 : Tree 12 := .close 32 0x86b996b898b686a58593983282a196509250954086b996b898b686a58593819390539832a6219650925091509640954091309053615260524051954053105210
private theorem box27768_6_gram24_checked : box27768_6_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram24_run (by decide +kernel)

private def box27768_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram23_right.bind (run row27768Orientation.signs 32 0x826482a364834273a3827382847282618621849086b963b996b8b39898b682b698328032862196506450435092509640954082b686a584a5b2648593a6539053a45263526152605242514051954053105210))).map Grid.toRows)
private def box27768_6_gram25_run0 : Option (Grid 12) := box27768_6_gram25_run0Rows.map Grid.ofRows
private theorem box27768_6_gram25_run0_eq : (box27768_6_gram23_right.bind (run row27768Orientation.signs 32 0x826482a364834273a3827382847282618621849086b963b996b8b39898b682b698328032862196506450435092509640954082b686a584a5b2648593a6539053a45263526152605242514051954053105210)) = box27768_6_gram25_run0 := by decide +kernel

private def box27768_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram25_run0.bind (run row27768Orientation.signs 9 0x826482a364834273a3827382847282618621))).map Grid.toRows)
private def box27768_6_gram25_run32 : Option (Grid 12) := box27768_6_gram25_run32Rows.map Grid.ofRows
private theorem box27768_6_gram25_run32_eq : (box27768_6_gram25_run0.bind (run row27768Orientation.signs 9 0x826482a364834273a3827382847282618621)) = box27768_6_gram25_run32 := by decide +kernel

private theorem box27768_6_gram25_run : box27768_6_gram23_right.bind (run row27768Orientation.signs 41 0x826482a364834273a3827382847282618621849086b963b996b8b39898b682b698328032862196506450435092509640954082b686a584a5b2648593a6539053a45263526152605242514051954053105210) = box27768_6_gram25_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x826482a364834273a3827382847282618621849086b963b996b8b39898b682b698328032862196506450435092509640954082b686a584a5b2648593a6539053a45263526152605242514051954053105210 box27768_6_gram25_run0_eq (box27768_6_gram25_run32_eq)

def box27768_6_gram25 : Tree 12 := .close 41 0x826482a364834273a3827382847282618621849086b963b996b8b39898b682b698328032862196506450435092509640954082b686a584a5b2648593a6539053a45263526152605242514051954053105210
private theorem box27768_6_gram25_checked : box27768_6_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram25_run (by decide +kernel)

def box27768_6_gram23 : Tree 12 := .split 13 0x90539832a321954092539053637282a1a2717321532152103210 0 5 (104081561684697) box27768_6_gram24 box27768_6_gram25
private theorem box27768_6_gram23_checked : box27768_6_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram23_run box27768_6_gram23_left_eq box27768_6_gram23_right_eq box27768_6_gram24_checked box27768_6_gram25_checked

private def box27768_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210))).map Grid.toRows)
private def box27768_6_gram26_run0 : Option (Grid 12) := box27768_6_gram26_run0Rows.map Grid.ofRows
private theorem box27768_6_gram26_run0_eq : (box27768_6_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210)) = box27768_6_gram26_run0 := by decide +kernel

private theorem box27768_6_gram26_run : box27768_6_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210) = box27768_6_gram26_run0 :=
  box27768_6_gram26_run0_eq

private def box27768_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram26_run0 0 0 0 5 (104081561684697) false).map Grid.toRows)
private def box27768_6_gram26_left : Option (Grid 12) := box27768_6_gram26_leftRows.map Grid.ofRows
private theorem box27768_6_gram26_left_eq : splitChild? row27768Orientation.signs box27768_6_gram26_run0 0 0 0 5 (104081561684697) false = box27768_6_gram26_left := by decide +kernel

private def box27768_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram26_run0 0 0 0 5 (104081561684697) true).map Grid.toRows)
private def box27768_6_gram26_right : Option (Grid 12) := box27768_6_gram26_rightRows.map Grid.ofRows
private theorem box27768_6_gram26_right_eq : splitChild? row27768Orientation.signs box27768_6_gram26_run0 0 0 0 5 (104081561684697) true = box27768_6_gram26_right := by decide +kernel

private def box27768_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram26_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983286718271762196509640715492539053615260527532954053105210))).map Grid.toRows)
private def box27768_6_gram27_run0 : Option (Grid 12) := box27768_6_gram27_run0Rows.map Grid.ofRows
private theorem box27768_6_gram27_run0_eq : (box27768_6_gram26_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983286718271762196509640715492539053615260527532954053105210)) = box27768_6_gram27_run0 := by decide +kernel

private theorem box27768_6_gram27_run : box27768_6_gram26_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983286718271762196509640715492539053615260527532954053105210) = box27768_6_gram27_run0 :=
  box27768_6_gram27_run0_eq

def box27768_6_gram27 : Tree 12 := .close 18 0x86b996b898b6983286718271762196509640715492539053615260527532954053105210
private theorem box27768_6_gram27_checked : box27768_6_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram27_run (by decide +kernel)

private def box27768_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram26_right.bind (run row27768Orientation.signs 19 0x826186b996b898b682b6983286717621965096409540b2649253905361526052405153105210))).map Grid.toRows)
private def box27768_6_gram28_run0 : Option (Grid 12) := box27768_6_gram28_run0Rows.map Grid.ofRows
private theorem box27768_6_gram28_run0_eq : (box27768_6_gram26_right.bind (run row27768Orientation.signs 19 0x826186b996b898b682b6983286717621965096409540b2649253905361526052405153105210)) = box27768_6_gram28_run0 := by decide +kernel

private theorem box27768_6_gram28_run : box27768_6_gram26_right.bind (run row27768Orientation.signs 19 0x826186b996b898b682b6983286717621965096409540b2649253905361526052405153105210) = box27768_6_gram28_run0 :=
  box27768_6_gram28_run0_eq

def box27768_6_gram28 : Tree 12 := .close 19 0x826186b996b898b682b6983286717621965096409540b2649253905361526052405153105210
private theorem box27768_6_gram28_checked : box27768_6_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram28_run (by decide +kernel)

def box27768_6_gram26 : Tree 12 := .split 4 0x8273764273213210 0 5 (104081561684697) box27768_6_gram27 box27768_6_gram28
private theorem box27768_6_gram26_checked : box27768_6_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram26_run box27768_6_gram26_left_eq box27768_6_gram26_right_eq box27768_6_gram27_checked box27768_6_gram28_checked

def box27768_6_gram22 : Tree 12 := .split 7 0x73a2a32182a7a271a25140515210 1 2 (69432981201273) box27768_6_gram23 box27768_6_gram26
private theorem box27768_6_gram22_checked : box27768_6_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram22_run box27768_6_gram22_left_eq box27768_6_gram22_right_eq box27768_6_gram23_checked box27768_6_gram26_checked

def box27768_6_gram16 : Tree 12 := .split 1 0x3210 0 5 (92715742484436) box27768_6_gram17 box27768_6_gram22
private theorem box27768_6_gram16_checked : box27768_6_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram16_run box27768_6_gram16_left_eq box27768_6_gram16_right_eq box27768_6_gram17_checked box27768_6_gram22_checked

def box27768_6_gram6 : Tree 12 := .split 0 0x0 1 2 (52976690162841) box27768_6_gram7 box27768_6_gram16
private theorem box27768_6_gram6_checked : box27768_6_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram6_run box27768_6_gram6_left_eq box27768_6_gram6_right_eq box27768_6_gram7_checked box27768_6_gram16_checked

def box27768_6_gram2 : Tree 12 := .split 0 0x0 0 5 (69984104083915) box27768_6_gram3 box27768_6_gram6
theorem box27768_6_gram2_checked : box27768_6_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram2_run box27768_6_gram2_left_eq box27768_6_gram2_right_eq box27768_6_gram3_checked box27768_6_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.Bounds

/-! # Gram checks for row 10569 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10569_13_gram1_run0 : Option (Grid 12) := box10569_13_gram1_run0Rows.map Grid.ofRows
private theorem box10569_13_gram1_run0_eq : (box10569_13_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438040314380)) = box10569_13_gram1_run0 := by decide +kernel

private theorem box10569_13_gram1_run : box10569_13_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438040314380) = box10569_13_gram1_run0 :=
  box10569_13_gram1_run0_eq

private def box10569_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram1_run0 0 0 7 8 (83911497607586) false).map Grid.toRows)
private def box10569_13_gram1_left : Option (Grid 12) := box10569_13_gram1_leftRows.map Grid.ofRows
private theorem box10569_13_gram1_left_eq : splitChild? row10569Orientation.signs box10569_13_gram1_run0 0 0 7 8 (83911497607586) false = box10569_13_gram1_left := by decide +kernel

private def box10569_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram1_run0 0 0 7 8 (83911497607586) true).map Grid.toRows)
private def box10569_13_gram1_right : Option (Grid 12) := box10569_13_gram1_rightRows.map Grid.ofRows
private theorem box10569_13_gram1_right_eq : splitChild? row10569Orientation.signs box10569_13_gram1_run0 0 0 7 8 (83911497607586) true = box10569_13_gram1_right := by decide +kernel

private def box10569_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram1_left.bind (run row10569Orientation.signs 14 0x21bab1a9a2b6b296a2b592b5b295b1a4ba94b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_13_gram2_run0 : Option (Grid 12) := box10569_13_gram2_run0Rows.map Grid.ofRows
private theorem box10569_13_gram2_run0_eq : (box10569_13_gram1_left.bind (run row10569Orientation.signs 14 0x21bab1a9a2b6b296a2b592b5b295b1a4ba94b9849874b4a898a7a874)) = box10569_13_gram2_run0 := by decide +kernel

private theorem box10569_13_gram2_run : box10569_13_gram1_left.bind (run row10569Orientation.signs 14 0x21bab1a9a2b6b296a2b592b5b295b1a4ba94b9849874b4a898a7a874) = box10569_13_gram2_run0 :=
  box10569_13_gram2_run0_eq

def box10569_13_gram2 : Tree 12 := .close 14 0x21bab1a9a2b6b296a2b592b5b295b1a4ba94b9849874b4a898a7a874
private theorem box10569_13_gram2_checked : box10569_13_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram2_run (by decide +kernel)

private def box10569_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a3878174403143804310))).map Grid.toRows)
private def box10569_13_gram3_run0 : Option (Grid 12) := box10569_13_gram3_run0Rows.map Grid.ofRows
private theorem box10569_13_gram3_run0_eq : (box10569_13_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a3878174403143804310)) = box10569_13_gram3_run0 := by decide +kernel

private theorem box10569_13_gram3_run : box10569_13_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a3878174403143804310) = box10569_13_gram3_run0 :=
  box10569_13_gram3_run0_eq

private def box10569_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram3_run0 0 0 4 11 (-158974129434861) false).map Grid.toRows)
private def box10569_13_gram3_left : Option (Grid 12) := box10569_13_gram3_leftRows.map Grid.ofRows
private theorem box10569_13_gram3_left_eq : splitChild? row10569Orientation.signs box10569_13_gram3_run0 0 0 4 11 (-158974129434861) false = box10569_13_gram3_left := by decide +kernel

private def box10569_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram3_run0 0 0 4 11 (-158974129434861) true).map Grid.toRows)
private def box10569_13_gram3_right : Option (Grid 12) := box10569_13_gram3_rightRows.map Grid.ofRows
private theorem box10569_13_gram3_right_eq : splitChild? row10569Orientation.signs box10569_13_gram3_run0 0 0 4 11 (-158974129434861) true = box10569_13_gram3_right := by decide +kernel

private def box10569_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram3_left.bind (run row10569Orientation.signs 31 0x40b8b09690749054705440839073807370435062605243b870a860a8a0b450b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184))).map Grid.toRows)
private def box10569_13_gram4_run0 : Option (Grid 12) := box10569_13_gram4_run0Rows.map Grid.ofRows
private theorem box10569_13_gram4_run0_eq : (box10569_13_gram3_left.bind (run row10569Orientation.signs 31 0x40b8b09690749054705440839073807370435062605243b870a860a8a0b450b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184)) = box10569_13_gram4_run0 := by decide +kernel

private theorem box10569_13_gram4_run : box10569_13_gram3_left.bind (run row10569Orientation.signs 31 0x40b8b09690749054705440839073807370435062605243b870a860a8a0b450b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184) = box10569_13_gram4_run0 :=
  box10569_13_gram4_run0_eq

def box10569_13_gram4 : Tree 12 := .close 31 0x40b8b09690749054705440839073807370435062605243b870a860a8a0b450b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184
private theorem box10569_13_gram4_checked : box10569_13_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram4_run (by decide +kernel)

private theorem box10569_13_gram5_run : box10569_13_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_13_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_13_gram3_right

private def box10569_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram3_right 0 0 7 8 (108989468240896) false).map Grid.toRows)
private def box10569_13_gram5_left : Option (Grid 12) := box10569_13_gram5_leftRows.map Grid.ofRows
private theorem box10569_13_gram5_left_eq : splitChild? row10569Orientation.signs box10569_13_gram3_right 0 0 7 8 (108989468240896) false = box10569_13_gram5_left := by decide +kernel

private def box10569_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram3_right 0 0 7 8 (108989468240896) true).map Grid.toRows)
private def box10569_13_gram5_right : Option (Grid 12) := box10569_13_gram5_rightRows.map Grid.ofRows
private theorem box10569_13_gram5_right_eq : splitChild? row10569Orientation.signs box10569_13_gram3_right 0 0 7 8 (108989468240896) true = box10569_13_gram5_right := by decide +kernel

private def box10569_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram5_left.bind (run row10569Orientation.signs 16 0x91b2b192b2912130321021b9b9a892b6b296b295b984987498a7b184a8748174))).map Grid.toRows)
private def box10569_13_gram6_run0 : Option (Grid 12) := box10569_13_gram6_run0Rows.map Grid.ofRows
private theorem box10569_13_gram6_run0_eq : (box10569_13_gram5_left.bind (run row10569Orientation.signs 16 0x91b2b192b2912130321021b9b9a892b6b296b295b984987498a7b184a8748174)) = box10569_13_gram6_run0 := by decide +kernel

private theorem box10569_13_gram6_run : box10569_13_gram5_left.bind (run row10569Orientation.signs 16 0x91b2b192b2912130321021b9b9a892b6b296b295b984987498a7b184a8748174) = box10569_13_gram6_run0 :=
  box10569_13_gram6_run0_eq

def box10569_13_gram6 : Tree 12 := .close 16 0x91b2b192b2912130321021b9b9a892b6b296b295b984987498a7b184a8748174
private theorem box10569_13_gram6_checked : box10569_13_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram6_run (by decide +kernel)

private def box10569_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram5_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397438793a893a7a39791a490a4a17493a893a7a39793a893a7a39793a893a7a39793a893a787a3a38787a37183632060a8a38798748174a873))).map Grid.toRows)
private def box10569_13_gram7_run0 : Option (Grid 12) := box10569_13_gram7_run0Rows.map Grid.ofRows
private theorem box10569_13_gram7_run0_eq : (box10569_13_gram5_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397438793a893a7a39791a490a4a17493a893a7a39793a893a7a39793a893a7a39793a893a787a3a38787a37183632060a8a38798748174a873)) = box10569_13_gram7_run0 := by decide +kernel

private theorem box10569_13_gram7_run : box10569_13_gram5_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397438793a893a7a39791a490a4a17493a893a7a39793a893a7a39793a893a7a39793a893a787a3a38787a37183632060a8a38798748174a873) = box10569_13_gram7_run0 :=
  box10569_13_gram7_run0_eq

private def box10569_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram7_run0 0 0 4 11 (-137092156546106) false).map Grid.toRows)
private def box10569_13_gram7_left : Option (Grid 12) := box10569_13_gram7_leftRows.map Grid.ofRows
private theorem box10569_13_gram7_left_eq : splitChild? row10569Orientation.signs box10569_13_gram7_run0 0 0 4 11 (-137092156546106) false = box10569_13_gram7_left := by decide +kernel

private def box10569_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram7_run0 0 0 4 11 (-137092156546106) true).map Grid.toRows)
private def box10569_13_gram7_right : Option (Grid 12) := box10569_13_gram7_rightRows.map Grid.ofRows
private theorem box10569_13_gram7_right_eq : splitChild? row10569Orientation.signs box10569_13_gram7_run0 0 0 4 11 (-137092156546106) true = box10569_13_gram7_right := by decide +kernel

private def box10569_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b29192609230213060a893a7a39790a4b984b17498a3a041903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a491a490a4ba84b184a17480a37183a04190314031))).map Grid.toRows)
private def box10569_13_gram8_run0 : Option (Grid 12) := box10569_13_gram8_run0Rows.map Grid.ofRows
private theorem box10569_13_gram8_run0_eq : (box10569_13_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b29192609230213060a893a7a39790a4b984b17498a3a041903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a491a490a4ba84b184a17480a37183a04190314031)) = box10569_13_gram8_run0 := by decide +kernel

private def box10569_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram8_run0.bind (run row10569Orientation.signs 5 0x40b8b062b29192609230))).map Grid.toRows)
private def box10569_13_gram8_run32 : Option (Grid 12) := box10569_13_gram8_run32Rows.map Grid.ofRows
private theorem box10569_13_gram8_run32_eq : (box10569_13_gram8_run0.bind (run row10569Orientation.signs 5 0x40b8b062b29192609230)) = box10569_13_gram8_run32 := by decide +kernel

private theorem box10569_13_gram8_run : box10569_13_gram7_left.bind (run row10569Orientation.signs 37 0x40b8b062b29192609230213060a893a7a39790a4b984b17498a3a041903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a491a490a4ba84b184a17480a37183a04190314031) = box10569_13_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0x40b8b062b29192609230213060a893a7a39790a4b984b17498a3a041903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a491a490a4ba84b184a17480a37183a04190314031 box10569_13_gram8_run0_eq (box10569_13_gram8_run32_eq)

def box10569_13_gram8 : Tree 12 := .close 37 0x40b8b062b29192609230213060a893a7a39790a4b984b17498a3a041903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a491a490a4ba84b184a17480a37183a04190314031
private theorem box10569_13_gram8_checked : box10569_13_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram8_run (by decide +kernel)

private def box10569_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram7_right.bind (run row10569Orientation.signs 18 0xa0419031923093a7a397439790a4a17487a380a37183a0419031b7a893a893a7a397b184))).map Grid.toRows)
private def box10569_13_gram9_run0 : Option (Grid 12) := box10569_13_gram9_run0Rows.map Grid.ofRows
private theorem box10569_13_gram9_run0_eq : (box10569_13_gram7_right.bind (run row10569Orientation.signs 18 0xa0419031923093a7a397439790a4a17487a380a37183a0419031b7a893a893a7a397b184)) = box10569_13_gram9_run0 := by decide +kernel

private theorem box10569_13_gram9_run : box10569_13_gram7_right.bind (run row10569Orientation.signs 18 0xa0419031923093a7a397439790a4a17487a380a37183a0419031b7a893a893a7a397b184) = box10569_13_gram9_run0 :=
  box10569_13_gram9_run0_eq

private def box10569_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram9_run0 0 0 4 11 (-126151170101728) false).map Grid.toRows)
private def box10569_13_gram9_left : Option (Grid 12) := box10569_13_gram9_leftRows.map Grid.ofRows
private theorem box10569_13_gram9_left_eq : splitChild? row10569Orientation.signs box10569_13_gram9_run0 0 0 4 11 (-126151170101728) false = box10569_13_gram9_left := by decide +kernel

private def box10569_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram9_run0 0 0 4 11 (-126151170101728) true).map Grid.toRows)
private def box10569_13_gram9_right : Option (Grid 12) := box10569_13_gram9_rightRows.map Grid.ofRows
private theorem box10569_13_gram9_right_eq : splitChild? row10569Orientation.signs box10569_13_gram9_run0 0 0 4 11 (-126151170101728) true = box10569_13_gram9_right := by decide +kernel

private def box10569_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b741403186ba43b8b3a8ba94b184b974b741))).map Grid.toRows)
private def box10569_13_gram10_run0 : Option (Grid 12) := box10569_13_gram10_run0Rows.map Grid.ofRows
private theorem box10569_13_gram10_run0_eq : (box10569_13_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b741403186ba43b8b3a8ba94b184b974b741)) = box10569_13_gram10_run0 := by decide +kernel

private theorem box10569_13_gram10_run : box10569_13_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b741403186ba43b8b3a8ba94b184b974b741) = box10569_13_gram10_run0 :=
  box10569_13_gram10_run0_eq

def box10569_13_gram10 : Tree 12 := .close 32 0x40b8b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b741403186ba43b8b3a8ba94b184b974b741
private theorem box10569_13_gram10_checked : box10569_13_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram10_run (by decide +kernel)

private def box10569_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94))).map Grid.toRows)
private def box10569_13_gram11_run0 : Option (Grid 12) := box10569_13_gram11_run0Rows.map Grid.ofRows
private theorem box10569_13_gram11_run0_eq : (box10569_13_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94)) = box10569_13_gram11_run0 := by decide +kernel

private theorem box10569_13_gram11_run : box10569_13_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94) = box10569_13_gram11_run0 :=
  box10569_13_gram11_run0_eq

private def box10569_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram11_run0 0 0 7 8 (117755145816159) false).map Grid.toRows)
private def box10569_13_gram11_left : Option (Grid 12) := box10569_13_gram11_leftRows.map Grid.ofRows
private theorem box10569_13_gram11_left_eq : splitChild? row10569Orientation.signs box10569_13_gram11_run0 0 0 7 8 (117755145816159) false = box10569_13_gram11_left := by decide +kernel

private def box10569_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram11_run0 0 0 7 8 (117755145816159) true).map Grid.toRows)
private def box10569_13_gram11_right : Option (Grid 12) := box10569_13_gram11_rightRows.map Grid.ofRows
private theorem box10569_13_gram11_right_eq : splitChild? row10569Orientation.signs box10569_13_gram11_run0 0 0 7 8 (117755145816159) true = box10569_13_gram11_right := by decide +kernel

private def box10569_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387))).map Grid.toRows)
private def box10569_13_gram12_run0 : Option (Grid 12) := box10569_13_gram12_run0Rows.map Grid.ofRows
private theorem box10569_13_gram12_run0_eq : (box10569_13_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387)) = box10569_13_gram12_run0 := by decide +kernel

private theorem box10569_13_gram12_run : box10569_13_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387) = box10569_13_gram12_run0 :=
  box10569_13_gram12_run0_eq

def box10569_13_gram12 : Tree 12 := .close 10 0xb09690a4b984b0849874b062403160a898a74387
private theorem box10569_13_gram12_checked : box10569_13_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram12_run (by decide +kernel)

private def box10569_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram11_right.bind (run row10569Orientation.signs 26 0xb09690a4b984b0846093b06290314031639063ba43a9b3a893a860a893a7a387438798a491a4ba94ba84b9849874a1747183a873))).map Grid.toRows)
private def box10569_13_gram13_run0 : Option (Grid 12) := box10569_13_gram13_run0Rows.map Grid.ofRows
private theorem box10569_13_gram13_run0_eq : (box10569_13_gram11_right.bind (run row10569Orientation.signs 26 0xb09690a4b984b0846093b06290314031639063ba43a9b3a893a860a893a7a387438798a491a4ba94ba84b9849874a1747183a873)) = box10569_13_gram13_run0 := by decide +kernel

private theorem box10569_13_gram13_run : box10569_13_gram11_right.bind (run row10569Orientation.signs 26 0xb09690a4b984b0846093b06290314031639063ba43a9b3a893a860a893a7a387438798a491a4ba94ba84b9849874a1747183a873) = box10569_13_gram13_run0 :=
  box10569_13_gram13_run0_eq

def box10569_13_gram13 : Tree 12 := .close 26 0xb09690a4b984b0846093b06290314031639063ba43a9b3a893a860a893a7a387438798a491a4ba94ba84b9849874a1747183a873
private theorem box10569_13_gram13_checked : box10569_13_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram13_run (by decide +kernel)

def box10569_13_gram11 : Tree 12 := .split 3 0x86ba86b4ba94 7 8 (117755145816159) box10569_13_gram12 box10569_13_gram13
private theorem box10569_13_gram11_checked : box10569_13_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram11_run box10569_13_gram11_left_eq box10569_13_gram11_right_eq box10569_13_gram12_checked box10569_13_gram13_checked

def box10569_13_gram9 : Tree 12 := .split 18 0xa0419031923093a7a397439790a4a17487a380a37183a0419031b7a893a893a7a397b184 4 11 (-126151170101728) box10569_13_gram10 box10569_13_gram11
private theorem box10569_13_gram9_checked : box10569_13_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram9_run box10569_13_gram9_left_eq box10569_13_gram9_right_eq box10569_13_gram10_checked box10569_13_gram11_checked

def box10569_13_gram7 : Tree 12 := .split 32 0x93a893a7a3974397438793a893a7a39791a490a4a17493a893a7a39793a893a7a39793a893a7a39793a893a787a3a38787a37183632060a8a38798748174a873 4 11 (-137092156546106) box10569_13_gram8 box10569_13_gram9
private theorem box10569_13_gram7_checked : box10569_13_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram7_run box10569_13_gram7_left_eq box10569_13_gram7_right_eq box10569_13_gram8_checked box10569_13_gram9_checked

def box10569_13_gram5 : Tree 12 := .split 0 0x0 7 8 (108989468240896) box10569_13_gram6 box10569_13_gram7
private theorem box10569_13_gram5_checked : box10569_13_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram5_run box10569_13_gram5_left_eq box10569_13_gram5_right_eq box10569_13_gram6_checked box10569_13_gram7_checked

def box10569_13_gram3 : Tree 12 := .split 7 0x87a34310a3878174403143804310 4 11 (-158974129434861) box10569_13_gram4 box10569_13_gram5
private theorem box10569_13_gram3_checked : box10569_13_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram3_run box10569_13_gram3_left_eq box10569_13_gram3_right_eq box10569_13_gram4_checked box10569_13_gram5_checked

def box10569_13_gram1 : Tree 12 := .split 16 0x4031438043104031438043104031438043104031438043104031438040314380 7 8 (83911497607586) box10569_13_gram2 box10569_13_gram3
theorem box10569_13_gram1_checked : box10569_13_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram1_run box10569_13_gram1_left_eq box10569_13_gram1_right_eq box10569_13_gram2_checked box10569_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

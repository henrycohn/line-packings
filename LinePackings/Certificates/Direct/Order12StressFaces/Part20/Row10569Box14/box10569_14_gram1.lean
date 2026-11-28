module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.Bounds

/-! # Gram checks for row 10569 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram0_left.bind (run row10569Orientation.signs 5 0x43804031438043b84031))).map Grid.toRows)
private def box10569_14_gram1_run0 : Option (Grid 12) := box10569_14_gram1_run0Rows.map Grid.ofRows
private theorem box10569_14_gram1_run0_eq : (box10569_14_gram0_left.bind (run row10569Orientation.signs 5 0x43804031438043b84031)) = box10569_14_gram1_run0 := by decide +kernel

private theorem box10569_14_gram1_run : box10569_14_gram0_left.bind (run row10569Orientation.signs 5 0x43804031438043b84031) = box10569_14_gram1_run0 :=
  box10569_14_gram1_run0_eq

private def box10569_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram1_run0 0 0 7 8 (84351170809030) false).map Grid.toRows)
private def box10569_14_gram1_left : Option (Grid 12) := box10569_14_gram1_leftRows.map Grid.ofRows
private theorem box10569_14_gram1_left_eq : splitChild? row10569Orientation.signs box10569_14_gram1_run0 0 0 7 8 (84351170809030) false = box10569_14_gram1_left := by decide +kernel

private def box10569_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram1_run0 0 0 7 8 (84351170809030) true).map Grid.toRows)
private def box10569_14_gram1_right : Option (Grid 12) := box10569_14_gram1_rightRows.map Grid.ofRows
private theorem box10569_14_gram1_right_eq : splitChild? row10569Orientation.signs box10569_14_gram1_run0 0 0 7 8 (84351170809030) true = box10569_14_gram1_right := by decide +kernel

private def box10569_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram1_left.bind (run row10569Orientation.signs 20 0x21bab1a9b9a7a2b6b29692b5b295b7a4b1a491a4ba94b794b9849874a1747183b4a898a7a8748174))).map Grid.toRows)
private def box10569_14_gram2_run0 : Option (Grid 12) := box10569_14_gram2_run0Rows.map Grid.ofRows
private theorem box10569_14_gram2_run0_eq : (box10569_14_gram1_left.bind (run row10569Orientation.signs 20 0x21bab1a9b9a7a2b6b29692b5b295b7a4b1a491a4ba94b794b9849874a1747183b4a898a7a8748174)) = box10569_14_gram2_run0 := by decide +kernel

private theorem box10569_14_gram2_run : box10569_14_gram1_left.bind (run row10569Orientation.signs 20 0x21bab1a9b9a7a2b6b29692b5b295b7a4b1a491a4ba94b794b9849874a1747183b4a898a7a8748174) = box10569_14_gram2_run0 :=
  box10569_14_gram2_run0_eq

def box10569_14_gram2 : Tree 12 := .close 20 0x21bab1a9b9a7a2b6b29692b5b295b7a4b1a491a4ba94b794b9849874a1747183b4a898a7a8748174
private theorem box10569_14_gram2_checked : box10569_14_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram2_run (by decide +kernel)

private def box10569_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram1_right.bind (run row10569Orientation.signs 4 0x708387a3a3878174))).map Grid.toRows)
private def box10569_14_gram3_run0 : Option (Grid 12) := box10569_14_gram3_run0Rows.map Grid.ofRows
private theorem box10569_14_gram3_run0_eq : (box10569_14_gram1_right.bind (run row10569Orientation.signs 4 0x708387a3a3878174)) = box10569_14_gram3_run0 := by decide +kernel

private theorem box10569_14_gram3_run : box10569_14_gram1_right.bind (run row10569Orientation.signs 4 0x708387a3a3878174) = box10569_14_gram3_run0 :=
  box10569_14_gram3_run0_eq

private def box10569_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram3_run0 0 0 4 11 (-158531125408842) false).map Grid.toRows)
private def box10569_14_gram3_left : Option (Grid 12) := box10569_14_gram3_leftRows.map Grid.ofRows
private theorem box10569_14_gram3_left_eq : splitChild? row10569Orientation.signs box10569_14_gram3_run0 0 0 4 11 (-158531125408842) false = box10569_14_gram3_left := by decide +kernel

private def box10569_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram3_run0 0 0 4 11 (-158531125408842) true).map Grid.toRows)
private def box10569_14_gram3_right : Option (Grid 12) := box10569_14_gram3_rightRows.map Grid.ofRows
private theorem box10569_14_gram3_right_eq : splitChild? row10569Orientation.signs box10569_14_gram3_run0 0 0 4 11 (-158531125408842) true = box10569_14_gram3_right := by decide +kernel

private def box10569_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram3_left.bind (run row10569Orientation.signs 28 0xb096b9a4b0849054408390735062605243b860a850b46594b384b0844083b0738043b74186ba64ba54ba43b8b3a7b7a4ba94b984b384b184))).map Grid.toRows)
private def box10569_14_gram4_run0 : Option (Grid 12) := box10569_14_gram4_run0Rows.map Grid.ofRows
private theorem box10569_14_gram4_run0_eq : (box10569_14_gram3_left.bind (run row10569Orientation.signs 28 0xb096b9a4b0849054408390735062605243b860a850b46594b384b0844083b0738043b74186ba64ba54ba43b8b3a7b7a4ba94b984b384b184)) = box10569_14_gram4_run0 := by decide +kernel

private theorem box10569_14_gram4_run : box10569_14_gram3_left.bind (run row10569Orientation.signs 28 0xb096b9a4b0849054408390735062605243b860a850b46594b384b0844083b0738043b74186ba64ba54ba43b8b3a7b7a4ba94b984b384b184) = box10569_14_gram4_run0 :=
  box10569_14_gram4_run0_eq

def box10569_14_gram4 : Tree 12 := .close 28 0xb096b9a4b0849054408390735062605243b860a850b46594b384b0844083b0738043b74186ba64ba54ba43b8b3a7b7a4ba94b984b384b184
private theorem box10569_14_gram4_checked : box10569_14_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram4_run (by decide +kernel)

private def box10569_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram3_right.bind (run row10569Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box10569_14_gram5_run0 : Option (Grid 12) := box10569_14_gram5_run0Rows.map Grid.ofRows
private theorem box10569_14_gram5_run0_eq : (box10569_14_gram3_right.bind (run row10569Orientation.signs 1 0x90a4)) = box10569_14_gram5_run0 := by decide +kernel

private theorem box10569_14_gram5_run : box10569_14_gram3_right.bind (run row10569Orientation.signs 1 0x90a4) = box10569_14_gram5_run0 :=
  box10569_14_gram5_run0_eq

private def box10569_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram5_run0 0 0 7 8 (109009276990530) false).map Grid.toRows)
private def box10569_14_gram5_left : Option (Grid 12) := box10569_14_gram5_leftRows.map Grid.ofRows
private theorem box10569_14_gram5_left_eq : splitChild? row10569Orientation.signs box10569_14_gram5_run0 0 0 7 8 (109009276990530) false = box10569_14_gram5_left := by decide +kernel

private def box10569_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram5_run0 0 0 7 8 (109009276990530) true).map Grid.toRows)
private def box10569_14_gram5_right : Option (Grid 12) := box10569_14_gram5_rightRows.map Grid.ofRows
private theorem box10569_14_gram5_right_eq : splitChild? row10569Orientation.signs box10569_14_gram5_run0 0 0 7 8 (109009276990530) true = box10569_14_gram5_right := by decide +kernel

private def box10569_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram5_left.bind (run row10569Orientation.signs 32 0xb0a8a09890b6b09690a460b26092b06292b1b2919031403193212130321021b9b9a8b0a860a893a792b6b296b295ba94b9849874b174b073b7a8b3a898a7a387ba84b184a8748174))).map Grid.toRows)
private def box10569_14_gram6_run0 : Option (Grid 12) := box10569_14_gram6_run0Rows.map Grid.ofRows
private theorem box10569_14_gram6_run0_eq : (box10569_14_gram5_left.bind (run row10569Orientation.signs 32 0xb0a8a09890b6b09690a460b26092b06292b1b2919031403193212130321021b9b9a8b0a860a893a792b6b296b295ba94b9849874b174b073b7a8b3a898a7a387ba84b184a8748174)) = box10569_14_gram6_run0 := by decide +kernel

private def box10569_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram6_run0.bind (run row10569Orientation.signs 4 0xb0a8a09890b6b096))).map Grid.toRows)
private def box10569_14_gram6_run32 : Option (Grid 12) := box10569_14_gram6_run32Rows.map Grid.ofRows
private theorem box10569_14_gram6_run32_eq : (box10569_14_gram6_run0.bind (run row10569Orientation.signs 4 0xb0a8a09890b6b096)) = box10569_14_gram6_run32 := by decide +kernel

private theorem box10569_14_gram6_run : box10569_14_gram5_left.bind (run row10569Orientation.signs 36 0xb0a8a09890b6b09690a460b26092b06292b1b2919031403193212130321021b9b9a8b0a860a893a792b6b296b295ba94b9849874b174b073b7a8b3a898a7a387ba84b184a8748174) = box10569_14_gram6_run32 :=
  run_from_eq row10569Orientation.signs 32 4 0xb0a8a09890b6b09690a460b26092b06292b1b2919031403193212130321021b9b9a8b0a860a893a792b6b296b295ba94b9849874b174b073b7a8b3a898a7a387ba84b184a8748174 box10569_14_gram6_run0_eq (box10569_14_gram6_run32_eq)

def box10569_14_gram6 : Tree 12 := .close 36 0xb0a8a09890b6b09690a460b26092b06292b1b2919031403193212130321021b9b9a8b0a860a893a792b6b296b295ba94b9849874b174b073b7a8b3a898a7a387ba84b184a8748174
private theorem box10569_14_gram6_checked : box10569_14_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram6_run (by decide +kernel)

private def box10569_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram5_right.bind (run row10569Orientation.signs 32 0x93a893a7a39743974387a17487a3718393a893a7a39793a893a7a39791a493a893a7a39793a893a7a387a17487a37183b0736320b7a8b3a860a8a387ba8498748174a873))).map Grid.toRows)
private def box10569_14_gram7_run0 : Option (Grid 12) := box10569_14_gram7_run0Rows.map Grid.ofRows
private theorem box10569_14_gram7_run0_eq : (box10569_14_gram5_right.bind (run row10569Orientation.signs 32 0x93a893a7a39743974387a17487a3718393a893a7a39793a893a7a39791a493a893a7a39793a893a7a387a17487a37183b0736320b7a8b3a860a8a387ba8498748174a873)) = box10569_14_gram7_run0 := by decide +kernel

private def box10569_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram7_run0.bind (run row10569Orientation.signs 2 0x93a893a7))).map Grid.toRows)
private def box10569_14_gram7_run32 : Option (Grid 12) := box10569_14_gram7_run32Rows.map Grid.ofRows
private theorem box10569_14_gram7_run32_eq : (box10569_14_gram7_run0.bind (run row10569Orientation.signs 2 0x93a893a7)) = box10569_14_gram7_run32 := by decide +kernel

private theorem box10569_14_gram7_run : box10569_14_gram5_right.bind (run row10569Orientation.signs 34 0x93a893a7a39743974387a17487a3718393a893a7a39793a893a7a39791a493a893a7a39793a893a7a387a17487a37183b0736320b7a8b3a860a8a387ba8498748174a873) = box10569_14_gram7_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x93a893a7a39743974387a17487a3718393a893a7a39793a893a7a39791a493a893a7a39793a893a7a387a17487a37183b0736320b7a8b3a860a8a387ba8498748174a873 box10569_14_gram7_run0_eq (box10569_14_gram7_run32_eq)

private def box10569_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram7_run32 0 0 4 11 (-136905664883820) false).map Grid.toRows)
private def box10569_14_gram7_left : Option (Grid 12) := box10569_14_gram7_leftRows.map Grid.ofRows
private theorem box10569_14_gram7_left_eq : splitChild? row10569Orientation.signs box10569_14_gram7_run32 0 0 4 11 (-136905664883820) false = box10569_14_gram7_left := by decide +kernel

private def box10569_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram7_run32 0 0 4 11 (-136905664883820) true).map Grid.toRows)
private def box10569_14_gram7_right : Option (Grid 12) := box10569_14_gram7_rightRows.map Grid.ofRows
private theorem box10569_14_gram7_right_eq : splitChild? row10569Orientation.signs box10569_14_gram7_run32 0 0 4 11 (-136905664883820) true = box10569_14_gram7_right := by decide +kernel

private def box10569_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram7_left.bind (run row10569Orientation.signs 32 0xb084b062b240421040b842b6b062b291403192609230213060a893a7a397439790a4b984b084b17498a380a3903140313290923086ba64ba43b893a893a7a3974397b9a491a490a4ba84b184a1747183a04190314031))).map Grid.toRows)
private def box10569_14_gram8_run0 : Option (Grid 12) := box10569_14_gram8_run0Rows.map Grid.ofRows
private theorem box10569_14_gram8_run0_eq : (box10569_14_gram7_left.bind (run row10569Orientation.signs 32 0xb084b062b240421040b842b6b062b291403192609230213060a893a7a397439790a4b984b084b17498a380a3903140313290923086ba64ba43b893a893a7a3974397b9a491a490a4ba84b184a1747183a04190314031)) = box10569_14_gram8_run0 := by decide +kernel

private def box10569_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram8_run0.bind (run row10569Orientation.signs 11 0xb084b062b240421040b842b6b062b291403192609230))).map Grid.toRows)
private def box10569_14_gram8_run32 : Option (Grid 12) := box10569_14_gram8_run32Rows.map Grid.ofRows
private theorem box10569_14_gram8_run32_eq : (box10569_14_gram8_run0.bind (run row10569Orientation.signs 11 0xb084b062b240421040b842b6b062b291403192609230)) = box10569_14_gram8_run32 := by decide +kernel

private theorem box10569_14_gram8_run : box10569_14_gram7_left.bind (run row10569Orientation.signs 43 0xb084b062b240421040b842b6b062b291403192609230213060a893a7a397439790a4b984b084b17498a380a3903140313290923086ba64ba43b893a893a7a3974397b9a491a490a4ba84b184a1747183a04190314031) = box10569_14_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 11 0xb084b062b240421040b842b6b062b291403192609230213060a893a7a397439790a4b984b084b17498a380a3903140313290923086ba64ba43b893a893a7a3974397b9a491a490a4ba84b184a1747183a04190314031 box10569_14_gram8_run0_eq (box10569_14_gram8_run32_eq)

def box10569_14_gram8 : Tree 12 := .close 43 0xb084b062b240421040b842b6b062b291403192609230213060a893a7a397439790a4b984b084b17498a380a3903140313290923086ba64ba43b893a893a7a3974397b9a491a490a4ba84b184a1747183a04190314031
private theorem box10569_14_gram8_checked : box10569_14_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram8_run (by decide +kernel)

private def box10569_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram7_right.bind (run row10569Orientation.signs 21 0xa0419031923093a7a397439791a490a4a17480a37183a0419031403193a893a7a39793a893a7a397b184))).map Grid.toRows)
private def box10569_14_gram9_run0 : Option (Grid 12) := box10569_14_gram9_run0Rows.map Grid.ofRows
private theorem box10569_14_gram9_run0_eq : (box10569_14_gram7_right.bind (run row10569Orientation.signs 21 0xa0419031923093a7a397439791a490a4a17480a37183a0419031403193a893a7a39793a893a7a397b184)) = box10569_14_gram9_run0 := by decide +kernel

private theorem box10569_14_gram9_run : box10569_14_gram7_right.bind (run row10569Orientation.signs 21 0xa0419031923093a7a397439791a490a4a17480a37183a0419031403193a893a7a39793a893a7a397b184) = box10569_14_gram9_run0 :=
  box10569_14_gram9_run0_eq

private def box10569_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram9_run0 0 0 4 11 (-126092934621309) false).map Grid.toRows)
private def box10569_14_gram9_left : Option (Grid 12) := box10569_14_gram9_leftRows.map Grid.ofRows
private theorem box10569_14_gram9_left_eq : splitChild? row10569Orientation.signs box10569_14_gram9_run0 0 0 4 11 (-126092934621309) false = box10569_14_gram9_left := by decide +kernel

private def box10569_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram9_run0 0 0 4 11 (-126092934621309) true).map Grid.toRows)
private def box10569_14_gram9_right : Option (Grid 12) := box10569_14_gram9_rightRows.map Grid.ofRows
private theorem box10569_14_gram9_right_eq : splitChild? row10569Orientation.signs box10569_14_gram9_run0 0 0 4 11 (-126092934621309) true = box10569_14_gram9_right := by decide +kernel

private def box10569_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram9_left.bind (run row10569Orientation.signs 32 0xb084b062b240421040b842b6b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b084b974b741403186ba64ba43b8ba94b184b974b741))).map Grid.toRows)
private def box10569_14_gram10_run0 : Option (Grid 12) := box10569_14_gram10_run0Rows.map Grid.ofRows
private theorem box10569_14_gram10_run0_eq : (box10569_14_gram9_left.bind (run row10569Orientation.signs 32 0xb084b062b240421040b842b6b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b084b974b741403186ba64ba43b8ba94b184b974b741)) = box10569_14_gram10_run0 := by decide +kernel

private def box10569_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram10_run0.bind (run row10569Orientation.signs 6 0xb084b062b240421040b842b6))).map Grid.toRows)
private def box10569_14_gram10_run32 : Option (Grid 12) := box10569_14_gram10_run32Rows.map Grid.ofRows
private theorem box10569_14_gram10_run32_eq : (box10569_14_gram10_run0.bind (run row10569Orientation.signs 6 0xb084b062b240421040b842b6)) = box10569_14_gram10_run32 := by decide +kernel

private theorem box10569_14_gram10_run : box10569_14_gram9_left.bind (run row10569Orientation.signs 38 0xb084b062b240421040b842b6b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b084b974b741403186ba64ba43b8ba94b184b974b741) = box10569_14_gram10_run32 :=
  run_from_eq row10569Orientation.signs 32 6 0xb084b062b240421040b842b6b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b084b974b741403186ba64ba43b8ba94b184b974b741 box10569_14_gram10_run0_eq (box10569_14_gram10_run32_eq)

def box10569_14_gram10 : Tree 12 := .close 38 0xb084b062b240421040b842b6b062b291213092b6b2913290213092636390329063a860a892636390329086ba63a860a8b29590a4ba94b084b974b741403186ba64ba43b8ba94b184b974b741
private theorem box10569_14_gram10_checked : box10569_14_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram10_run (by decide +kernel)

private def box10569_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94))).map Grid.toRows)
private def box10569_14_gram11_run0 : Option (Grid 12) := box10569_14_gram11_run0Rows.map Grid.ofRows
private theorem box10569_14_gram11_run0_eq : (box10569_14_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94)) = box10569_14_gram11_run0 := by decide +kernel

private theorem box10569_14_gram11_run : box10569_14_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94) = box10569_14_gram11_run0 :=
  box10569_14_gram11_run0_eq

private def box10569_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram11_run0 0 0 7 8 (117395511390493) false).map Grid.toRows)
private def box10569_14_gram11_left : Option (Grid 12) := box10569_14_gram11_leftRows.map Grid.ofRows
private theorem box10569_14_gram11_left_eq : splitChild? row10569Orientation.signs box10569_14_gram11_run0 0 0 7 8 (117395511390493) false = box10569_14_gram11_left := by decide +kernel

private def box10569_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram11_run0 0 0 7 8 (117395511390493) true).map Grid.toRows)
private def box10569_14_gram11_right : Option (Grid 12) := box10569_14_gram11_rightRows.map Grid.ofRows
private theorem box10569_14_gram11_right_eq : splitChild? row10569Orientation.signs box10569_14_gram11_run0 0 0 7 8 (117395511390493) true = box10569_14_gram11_right := by decide +kernel

private def box10569_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram11_left.bind (run row10569Orientation.signs 13 0xb09690a4b984b08498749031403160a898a793a7a3874387a874))).map Grid.toRows)
private def box10569_14_gram12_run0 : Option (Grid 12) := box10569_14_gram12_run0Rows.map Grid.ofRows
private theorem box10569_14_gram12_run0_eq : (box10569_14_gram11_left.bind (run row10569Orientation.signs 13 0xb09690a4b984b08498749031403160a898a793a7a3874387a874)) = box10569_14_gram12_run0 := by decide +kernel

private theorem box10569_14_gram12_run : box10569_14_gram11_left.bind (run row10569Orientation.signs 13 0xb09690a4b984b08498749031403160a898a793a7a3874387a874) = box10569_14_gram12_run0 :=
  box10569_14_gram12_run0_eq

def box10569_14_gram12 : Tree 12 := .close 13 0xb09690a4b984b08498749031403160a898a793a7a3874387a874
private theorem box10569_14_gram12_checked : box10569_14_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram12_run (by decide +kernel)

private def box10569_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram11_right.bind (run row10569Orientation.signs 28 0xb09690a4b984b084a0746093704390314031639063bab3a893a843a860a893a7a387438798a491a4ba94ba84b9849874a17471837083a873))).map Grid.toRows)
private def box10569_14_gram13_run0 : Option (Grid 12) := box10569_14_gram13_run0Rows.map Grid.ofRows
private theorem box10569_14_gram13_run0_eq : (box10569_14_gram11_right.bind (run row10569Orientation.signs 28 0xb09690a4b984b084a0746093704390314031639063bab3a893a843a860a893a7a387438798a491a4ba94ba84b9849874a17471837083a873)) = box10569_14_gram13_run0 := by decide +kernel

private theorem box10569_14_gram13_run : box10569_14_gram11_right.bind (run row10569Orientation.signs 28 0xb09690a4b984b084a0746093704390314031639063bab3a893a843a860a893a7a387438798a491a4ba94ba84b9849874a17471837083a873) = box10569_14_gram13_run0 :=
  box10569_14_gram13_run0_eq

def box10569_14_gram13 : Tree 12 := .close 28 0xb09690a4b984b084a0746093704390314031639063bab3a893a843a860a893a7a387438798a491a4ba94ba84b9849874a17471837083a873
private theorem box10569_14_gram13_checked : box10569_14_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram13_run (by decide +kernel)

def box10569_14_gram11 : Tree 12 := .split 3 0x86ba86b4ba94 7 8 (117395511390493) box10569_14_gram12 box10569_14_gram13
private theorem box10569_14_gram11_checked : box10569_14_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram11_run box10569_14_gram11_left_eq box10569_14_gram11_right_eq box10569_14_gram12_checked box10569_14_gram13_checked

def box10569_14_gram9 : Tree 12 := .split 21 0xa0419031923093a7a397439791a490a4a17480a37183a0419031403193a893a7a39793a893a7a397b184 4 11 (-126092934621309) box10569_14_gram10 box10569_14_gram11
private theorem box10569_14_gram9_checked : box10569_14_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram9_run box10569_14_gram9_left_eq box10569_14_gram9_right_eq box10569_14_gram10_checked box10569_14_gram11_checked

def box10569_14_gram7 : Tree 12 := .split 34 0x93a893a7a39743974387a17487a3718393a893a7a39793a893a7a39791a493a893a7a39793a893a7a387a17487a37183b0736320b7a8b3a860a8a387ba8498748174a873 4 11 (-136905664883820) box10569_14_gram8 box10569_14_gram9
private theorem box10569_14_gram7_checked : box10569_14_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram7_run box10569_14_gram7_left_eq box10569_14_gram7_right_eq box10569_14_gram8_checked box10569_14_gram9_checked

def box10569_14_gram5 : Tree 12 := .split 1 0x90a4 7 8 (109009276990530) box10569_14_gram6 box10569_14_gram7
private theorem box10569_14_gram5_checked : box10569_14_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram5_run box10569_14_gram5_left_eq box10569_14_gram5_right_eq box10569_14_gram6_checked box10569_14_gram7_checked

def box10569_14_gram3 : Tree 12 := .split 4 0x708387a3a3878174 4 11 (-158531125408842) box10569_14_gram4 box10569_14_gram5
private theorem box10569_14_gram3_checked : box10569_14_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram3_run box10569_14_gram3_left_eq box10569_14_gram3_right_eq box10569_14_gram4_checked box10569_14_gram5_checked

def box10569_14_gram1 : Tree 12 := .split 5 0x43804031438043b84031 7 8 (84351170809030) box10569_14_gram2 box10569_14_gram3
theorem box10569_14_gram1_checked : box10569_14_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram1_run box10569_14_gram1_left_eq box10569_14_gram1_right_eq box10569_14_gram2_checked box10569_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

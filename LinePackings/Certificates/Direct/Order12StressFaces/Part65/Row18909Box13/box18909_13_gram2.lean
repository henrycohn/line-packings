module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_13_gram2_run0 : Option (Grid 12) := box18909_13_gram2_run0Rows.map Grid.ofRows
private theorem box18909_13_gram2_run0_eq : (box18909_13_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_13_gram2_run0 := by decide +kernel

private theorem box18909_13_gram2_run : box18909_13_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_13_gram2_run0 :=
  box18909_13_gram2_run0_eq

private def box18909_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram2_run0 0 0 1 9 (72490588426961) false).map Grid.toRows)
private def box18909_13_gram2_left : Option (Grid 12) := box18909_13_gram2_leftRows.map Grid.ofRows
private theorem box18909_13_gram2_left_eq : splitChild? row18909Orientation.signs box18909_13_gram2_run0 0 0 1 9 (72490588426961) false = box18909_13_gram2_left := by decide +kernel

private def box18909_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram2_run0 0 0 1 9 (72490588426961) true).map Grid.toRows)
private def box18909_13_gram2_right : Option (Grid 12) := box18909_13_gram2_rightRows.map Grid.ofRows
private theorem box18909_13_gram2_right_eq : splitChild? row18909Orientation.signs box18909_13_gram2_run0 0 0 1 9 (72490588426961) true = box18909_13_gram2_right := by decide +kernel

private theorem box18909_13_gram3_run : box18909_13_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram2_left

private def box18909_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram2_left 0 0 5 9 (28032179249857) false).map Grid.toRows)
private def box18909_13_gram3_left : Option (Grid 12) := box18909_13_gram3_leftRows.map Grid.ofRows
private theorem box18909_13_gram3_left_eq : splitChild? row18909Orientation.signs box18909_13_gram2_left 0 0 5 9 (28032179249857) false = box18909_13_gram3_left := by decide +kernel

private def box18909_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram2_left 0 0 5 9 (28032179249857) true).map Grid.toRows)
private def box18909_13_gram3_right : Option (Grid 12) := box18909_13_gram3_rightRows.map Grid.ofRows
private theorem box18909_13_gram3_right_eq : splitChild? row18909Orientation.signs box18909_13_gram2_left 0 0 5 9 (28032179249857) true = box18909_13_gram3_right := by decide +kernel

private def box18909_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram3_left.bind (run row18909Orientation.signs 32 0xb5988594213032105496b296b9868695649563959865859498536453925321536532854182312130321054968695985376536453215365325391439121303210639521536532639021303210915321536052539193519051854185319031503121303210819391532153549153919351))).map Grid.toRows)
private def box18909_13_gram4_run0 : Option (Grid 12) := box18909_13_gram4_run0Rows.map Grid.ofRows
private theorem box18909_13_gram4_run0_eq : (box18909_13_gram3_left.bind (run row18909Orientation.signs 32 0xb5988594213032105496b296b9868695649563959865859498536453925321536532854182312130321054968695985376536453215365325391439121303210639521536532639021303210915321536052539193519051854185319031503121303210819391532153549153919351)) = box18909_13_gram4_run0 := by decide +kernel

private def box18909_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram4_run0.bind (run row18909Orientation.signs 24 0xb5988594213032105496b296b98686956495639598658594985364539253215365328541823121303210549686959853))).map Grid.toRows)
private def box18909_13_gram4_run32 : Option (Grid 12) := box18909_13_gram4_run32Rows.map Grid.ofRows
private theorem box18909_13_gram4_run32_eq : (box18909_13_gram4_run0.bind (run row18909Orientation.signs 24 0xb5988594213032105496b296b98686956495639598658594985364539253215365328541823121303210549686959853)) = box18909_13_gram4_run32 := by decide +kernel

private theorem box18909_13_gram4_run : box18909_13_gram3_left.bind (run row18909Orientation.signs 56 0xb5988594213032105496b296b9868695649563959865859498536453925321536532854182312130321054968695985376536453215365325391439121303210639521536532639021303210915321536052539193519051854185319031503121303210819391532153549153919351) = box18909_13_gram4_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0xb5988594213032105496b296b9868695649563959865859498536453925321536532854182312130321054968695985376536453215365325391439121303210639521536532639021303210915321536052539193519051854185319031503121303210819391532153549153919351 box18909_13_gram4_run0_eq (box18909_13_gram4_run32_eq)

private def box18909_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram4_run32 0 0 1 9 (49590578424463) false).map Grid.toRows)
private def box18909_13_gram4_left : Option (Grid 12) := box18909_13_gram4_leftRows.map Grid.ofRows
private theorem box18909_13_gram4_left_eq : splitChild? row18909Orientation.signs box18909_13_gram4_run32 0 0 1 9 (49590578424463) false = box18909_13_gram4_left := by decide +kernel

private def box18909_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram4_run32 0 0 1 9 (49590578424463) true).map Grid.toRows)
private def box18909_13_gram4_right : Option (Grid 12) := box18909_13_gram4_rightRows.map Grid.ofRows
private theorem box18909_13_gram4_right_eq : splitChild? row18909Orientation.signs box18909_13_gram4_run32 0 0 1 9 (49590578424463) true = box18909_13_gram4_right := by decide +kernel

private def box18909_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram4_left.bind (run row18909Orientation.signs 32 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532769185915391935140515031438021303210b5985496b2964296b9868695639561959865b26581946194925382532153b5626532859154915391439121303210))).map Grid.toRows)
private def box18909_13_gram5_run0 : Option (Grid 12) := box18909_13_gram5_run0Rows.map Grid.ofRows
private theorem box18909_13_gram5_run0_eq : (box18909_13_gram4_left.bind (run row18909Orientation.signs 32 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532769185915391935140515031438021303210b5985496b2964296b9868695639561959865b26581946194925382532153b5626532859154915391439121303210)) = box18909_13_gram5_run0 := by decide +kernel

private def box18909_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram5_run0.bind (run row18909Orientation.signs 32 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532))).map Grid.toRows)
private def box18909_13_gram5_run32 : Option (Grid 12) := box18909_13_gram5_run32Rows.map Grid.ofRows
private theorem box18909_13_gram5_run32_eq : (box18909_13_gram5_run0.bind (run row18909Orientation.signs 32 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532)) = box18909_13_gram5_run32 := by decide +kernel

private def box18909_13_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram5_run32.bind (run row18909Orientation.signs 8 0x4052428082b6b296b265865392534253))).map Grid.toRows)
private def box18909_13_gram5_run64 : Option (Grid 12) := box18909_13_gram5_run64Rows.map Grid.ofRows
private theorem box18909_13_gram5_run64_eq : (box18909_13_gram5_run32.bind (run row18909Orientation.signs 8 0x4052428082b6b296b265865392534253)) = box18909_13_gram5_run64 := by decide +kernel

private theorem box18909_13_gram5_run : box18909_13_gram4_left.bind (run row18909Orientation.signs 72 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532769185915391935140515031438021303210b5985496b2964296b9868695639561959865b26581946194925382532153b5626532859154915391439121303210) = box18909_13_gram5_run64 :=
  run_from_eq row18909Orientation.signs 32 40 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532769185915391935140515031438021303210b5985496b2964296b9868695639561959865b26581946194925382532153b5626532859154915391439121303210 box18909_13_gram5_run0_eq (run_from_eq row18909Orientation.signs 32 8 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532 box18909_13_gram5_run32_eq (box18909_13_gram5_run64_eq))

def box18909_13_gram5 : Tree 12 := .close 72 0x4052428082b6b296b265865392534253b56280526532b59185914380824085203210b19882b65496b2964296b986927686956395b1959865b26585948194b1837263b163925342532153b562b3626532769185915391935140515031438021303210b5985496b2964296b9868695639561959865b26581946194925382532153b5626532859154915391439121303210
private theorem box18909_13_gram5_checked : box18909_13_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram5_run (by decide +kernel)

private def box18909_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram4_right.bind (run row18909Orientation.signs 5 0x63546532549153914391))).map Grid.toRows)
private def box18909_13_gram6_run0 : Option (Grid 12) := box18909_13_gram6_run0Rows.map Grid.ofRows
private theorem box18909_13_gram6_run0_eq : (box18909_13_gram4_right.bind (run row18909Orientation.signs 5 0x63546532549153914391)) = box18909_13_gram6_run0 := by decide +kernel

private theorem box18909_13_gram6_run : box18909_13_gram4_right.bind (run row18909Orientation.signs 5 0x63546532549153914391) = box18909_13_gram6_run0 :=
  box18909_13_gram6_run0_eq

def box18909_13_gram6 : Tree 12 := .close 5 0x63546532549153914391
private theorem box18909_13_gram6_checked : box18909_13_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram6_run (by decide +kernel)

def box18909_13_gram4 : Tree 12 := .split 56 0xb5988594213032105496b296b9868695649563959865859498536453925321536532854182312130321054968695985376536453215365325391439121303210639521536532639021303210915321536052539193519051854185319031503121303210819391532153549153919351 1 9 (49590578424463) box18909_13_gram5 box18909_13_gram6
private theorem box18909_13_gram4_checked : box18909_13_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram4_run box18909_13_gram4_left_eq box18909_13_gram4_right_eq box18909_13_gram5_checked box18909_13_gram6_checked

private def box18909_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram3_right.bind (run row18909Orientation.signs 1 0x9351))).map Grid.toRows)
private def box18909_13_gram7_run0 : Option (Grid 12) := box18909_13_gram7_run0Rows.map Grid.ofRows
private theorem box18909_13_gram7_run0_eq : (box18909_13_gram3_right.bind (run row18909Orientation.signs 1 0x9351)) = box18909_13_gram7_run0 := by decide +kernel

private theorem box18909_13_gram7_run : box18909_13_gram3_right.bind (run row18909Orientation.signs 1 0x9351) = box18909_13_gram7_run0 :=
  box18909_13_gram7_run0_eq

private def box18909_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram7_run0 0 0 3 9 (-138767934470195) false).map Grid.toRows)
private def box18909_13_gram7_left : Option (Grid 12) := box18909_13_gram7_leftRows.map Grid.ofRows
private theorem box18909_13_gram7_left_eq : splitChild? row18909Orientation.signs box18909_13_gram7_run0 0 0 3 9 (-138767934470195) false = box18909_13_gram7_left := by decide +kernel

private def box18909_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram7_run0 0 0 3 9 (-138767934470195) true).map Grid.toRows)
private def box18909_13_gram7_right : Option (Grid 12) := box18909_13_gram7_rightRows.map Grid.ofRows
private theorem box18909_13_gram7_right_eq : splitChild? row18909Orientation.signs box18909_13_gram7_run0 0 0 3 9 (-138767934470195) true = box18909_13_gram7_right := by decide +kernel

private def box18909_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram7_left.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032859153914391935190315031639091302130321021536052539193519831903180315031913021303210b498a397639781939083215353919351983195319031))).map Grid.toRows)
private def box18909_13_gram8_run0 : Option (Grid 12) := box18909_13_gram8_run0Rows.map Grid.ofRows
private theorem box18909_13_gram8_run0_eq : (box18909_13_gram7_left.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032859153914391935190315031639091302130321021536052539193519831903180315031913021303210b498a397639781939083215353919351983195319031)) = box18909_13_gram8_run0 := by decide +kernel

private def box18909_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram8_run0.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032))).map Grid.toRows)
private def box18909_13_gram8_run32 : Option (Grid 12) := box18909_13_gram8_run32Rows.map Grid.ofRows
private theorem box18909_13_gram8_run32_eq : (box18909_13_gram8_run0.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032)) = box18909_13_gram8_run32 := by decide +kernel

private def box18909_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram8_run32.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b6639598538253))).map Grid.toRows)
private def box18909_13_gram8_run64 : Option (Grid 12) := box18909_13_gram8_run64Rows.map Grid.ofRows
private theorem box18909_13_gram8_run64_eq : (box18909_13_gram8_run32.bind (run row18909Orientation.signs 32 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b6639598538253)) = box18909_13_gram8_run64 := by decide +kernel

private def box18909_13_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram8_run64.bind (run row18909Orientation.signs 7 0x309490a3a953a352a05293519531))).map Grid.toRows)
private def box18909_13_gram8_run96 : Option (Grid 12) := box18909_13_gram8_run96Rows.map Grid.ofRows
private theorem box18909_13_gram8_run96_eq : (box18909_13_gram8_run64.bind (run row18909Orientation.signs 7 0x309490a3a953a352a05293519531)) = box18909_13_gram8_run96 := by decide +kernel

private theorem box18909_13_gram8_run : box18909_13_gram7_left.bind (run row18909Orientation.signs 103 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032859153914391935190315031639091302130321021536052539193519831903180315031913021303210b498a397639781939083215353919351983195319031) = box18909_13_gram8_run96 :=
  run_from_eq row18909Orientation.signs 32 71 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032859153914391935190315031639091302130321021536052539193519831903180315031913021303210b498a397639781939083215353919351983195319031 box18909_13_gram8_run0_eq (run_from_eq row18909Orientation.signs 32 39 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032 box18909_13_gram8_run32_eq (run_from_eq row18909Orientation.signs 32 7 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b6639598538253 box18909_13_gram8_run64_eq (box18909_13_gram8_run96_eq)))

def box18909_13_gram8 : Tree 12 := .close 103 0x309490a3a953a352a0529351953132505310a263a653508265328591a6719130852082b6869563956195a965a2659853a653825365328591539193519031503143803210b29882b66395985382532153653285915391b291913021303210b198b9868695639598539253215361526532859193519031403163904380913021303210b18498532153605265326032859153914391935190315031639091302130321021536052539193519831903180315031913021303210b498a397639781939083215353919351983195319031
private theorem box18909_13_gram8_checked : box18909_13_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram8_run (by decide +kernel)

private theorem box18909_13_gram9_run : box18909_13_gram7_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram7_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram7_right

private def box18909_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram7_right 0 0 1 9 (50086440264644) false).map Grid.toRows)
private def box18909_13_gram9_left : Option (Grid 12) := box18909_13_gram9_leftRows.map Grid.ofRows
private theorem box18909_13_gram9_left_eq : splitChild? row18909Orientation.signs box18909_13_gram7_right 0 0 1 9 (50086440264644) false = box18909_13_gram9_left := by decide +kernel

private def box18909_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram7_right 0 0 1 9 (50086440264644) true).map Grid.toRows)
private def box18909_13_gram9_right : Option (Grid 12) := box18909_13_gram9_rightRows.map Grid.ofRows
private theorem box18909_13_gram9_right_eq : splitChild? row18909Orientation.signs box18909_13_gram7_right 0 0 1 9 (50086440264644) true = box18909_13_gram9_right := by decide +kernel

private def box18909_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram9_left.bind (run row18909Orientation.signs 11 0x76936395615265328541639061945491439190519831))).map Grid.toRows)
private def box18909_13_gram10_run0 : Option (Grid 12) := box18909_13_gram10_run0Rows.map Grid.ofRows
private theorem box18909_13_gram10_run0_eq : (box18909_13_gram9_left.bind (run row18909Orientation.signs 11 0x76936395615265328541639061945491439190519831)) = box18909_13_gram10_run0 := by decide +kernel

private theorem box18909_13_gram10_run : box18909_13_gram9_left.bind (run row18909Orientation.signs 11 0x76936395615265328541639061945491439190519831) = box18909_13_gram10_run0 :=
  box18909_13_gram10_run0_eq

private def box18909_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram10_run0 0 0 5 9 (48864195302129) false).map Grid.toRows)
private def box18909_13_gram10_left : Option (Grid 12) := box18909_13_gram10_leftRows.map Grid.ofRows
private theorem box18909_13_gram10_left_eq : splitChild? row18909Orientation.signs box18909_13_gram10_run0 0 0 5 9 (48864195302129) false = box18909_13_gram10_left := by decide +kernel

private def box18909_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram10_run0 0 0 5 9 (48864195302129) true).map Grid.toRows)
private def box18909_13_gram10_right : Option (Grid 12) := box18909_13_gram10_rightRows.map Grid.ofRows
private theorem box18909_13_gram10_right_eq : splitChild? row18909Orientation.signs box18909_13_gram10_run0 0 0 5 9 (48864195302129) true = box18909_13_gram10_right := by decide +kernel

private def box18909_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram10_left.bind (run row18909Orientation.signs 10 0x2153814364536532321063952153653254915391))).map Grid.toRows)
private def box18909_13_gram11_run0 : Option (Grid 12) := box18909_13_gram11_run0Rows.map Grid.ofRows
private theorem box18909_13_gram11_run0_eq : (box18909_13_gram10_left.bind (run row18909Orientation.signs 10 0x2153814364536532321063952153653254915391)) = box18909_13_gram11_run0 := by decide +kernel

private theorem box18909_13_gram11_run : box18909_13_gram10_left.bind (run row18909Orientation.signs 10 0x2153814364536532321063952153653254915391) = box18909_13_gram11_run0 :=
  box18909_13_gram11_run0_eq

private def box18909_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram11_run0 0 0 3 9 (-120256698519117) false).map Grid.toRows)
private def box18909_13_gram11_left : Option (Grid 12) := box18909_13_gram11_leftRows.map Grid.ofRows
private theorem box18909_13_gram11_left_eq : splitChild? row18909Orientation.signs box18909_13_gram11_run0 0 0 3 9 (-120256698519117) false = box18909_13_gram11_left := by decide +kernel

private def box18909_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram11_run0 0 0 3 9 (-120256698519117) true).map Grid.toRows)
private def box18909_13_gram11_right : Option (Grid 12) := box18909_13_gram11_rightRows.map Grid.ofRows
private theorem box18909_13_gram11_right_eq : splitChild? row18909Orientation.signs box18909_13_gram11_run0 0 0 3 9 (-120256698519117) true = box18909_13_gram11_right := by decide +kernel

private def box18909_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram11_left.bind (run row18909Orientation.signs 32 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b2659263985392534253b562653285917591405150313210b598639754964296b9868695649563957593985321538543814365328591539143919831438021303210))).map Grid.toRows)
private def box18909_13_gram12_run0 : Option (Grid 12) := box18909_13_gram12_run0Rows.map Grid.ofRows
private theorem box18909_13_gram12_run0_eq : (box18909_13_gram11_left.bind (run row18909Orientation.signs 32 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b2659263985392534253b562653285917591405150313210b598639754964296b9868695649563957593985321538543814365328591539143919831438021303210)) = box18909_13_gram12_run0 := by decide +kernel

private def box18909_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram12_run0.bind (run row18909Orientation.signs 32 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b265))).map Grid.toRows)
private def box18909_13_gram12_run32 : Option (Grid 12) := box18909_13_gram12_run32Rows.map Grid.ofRows
private theorem box18909_13_gram12_run32_eq : (box18909_13_gram12_run0.bind (run row18909Orientation.signs 32 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b265)) = box18909_13_gram12_run32 := by decide +kernel

private def box18909_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram12_run32.bind (run row18909Orientation.signs 18 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195))).map Grid.toRows)
private def box18909_13_gram12_run64 : Option (Grid 12) := box18909_13_gram12_run64Rows.map Grid.ofRows
private theorem box18909_13_gram12_run64_eq : (box18909_13_gram12_run32.bind (run row18909Orientation.signs 18 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195)) = box18909_13_gram12_run64 := by decide +kernel

private theorem box18909_13_gram12_run : box18909_13_gram11_left.bind (run row18909Orientation.signs 82 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b2659263985392534253b562653285917591405150313210b598639754964296b9868695649563957593985321538543814365328591539143919831438021303210) = box18909_13_gram12_run64 :=
  run_from_eq row18909Orientation.signs 32 50 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b2659263985392534253b562653285917591405150313210b598639754964296b9868695649563957593985321538543814365328591539143919831438021303210 box18909_13_gram12_run0_eq (run_from_eq row18909Orientation.signs 32 18 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b265 box18909_13_gram12_run32_eq (box18909_13_gram12_run64_eq))

def box18909_13_gram12 : Tree 12 := .close 82 0x82b6b2968653925382536532b9a18591b291a97132408520b19882b6429686956395b195a195a975b9659865b2658594b58375639263b16371639253825342538143b562b36265328591405185414380324054964296b98686957695649563956195b2659263985392534253b562653285917591405150313210b598639754964296b9868695649563957593985321538543814365328591539143919831438021303210
private theorem box18909_13_gram12_checked : box18909_13_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram12_run (by decide +kernel)

private def box18909_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram11_right.bind (run row18909Orientation.signs 32 0xa19521538143a9713210a195a971438021303210a1952153a971a1959853a97121303210a1958591a971a1959853a97140515031a195a965719321538143653285915391438021303210))).map Grid.toRows)
private def box18909_13_gram13_run0 : Option (Grid 12) := box18909_13_gram13_run0Rows.map Grid.ofRows
private theorem box18909_13_gram13_run0_eq : (box18909_13_gram11_right.bind (run row18909Orientation.signs 32 0xa19521538143a9713210a195a971438021303210a1952153a971a1959853a97121303210a1958591a971a1959853a97140515031a195a965719321538143653285915391438021303210)) = box18909_13_gram13_run0 := by decide +kernel

private def box18909_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram13_run0.bind (run row18909Orientation.signs 5 0xa19521538143a9713210))).map Grid.toRows)
private def box18909_13_gram13_run32 : Option (Grid 12) := box18909_13_gram13_run32Rows.map Grid.ofRows
private theorem box18909_13_gram13_run32_eq : (box18909_13_gram13_run0.bind (run row18909Orientation.signs 5 0xa19521538143a9713210)) = box18909_13_gram13_run32 := by decide +kernel

private theorem box18909_13_gram13_run : box18909_13_gram11_right.bind (run row18909Orientation.signs 37 0xa19521538143a9713210a195a971438021303210a1952153a971a1959853a97121303210a1958591a971a1959853a97140515031a195a965719321538143653285915391438021303210) = box18909_13_gram13_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0xa19521538143a9713210a195a971438021303210a1952153a971a1959853a97121303210a1958591a971a1959853a97140515031a195a965719321538143653285915391438021303210 box18909_13_gram13_run0_eq (box18909_13_gram13_run32_eq)

private def box18909_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram13_run32 0 0 1 9 (38884366183486) false).map Grid.toRows)
private def box18909_13_gram13_left : Option (Grid 12) := box18909_13_gram13_leftRows.map Grid.ofRows
private theorem box18909_13_gram13_left_eq : splitChild? row18909Orientation.signs box18909_13_gram13_run32 0 0 1 9 (38884366183486) false = box18909_13_gram13_left := by decide +kernel

private def box18909_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram13_run32 0 0 1 9 (38884366183486) true).map Grid.toRows)
private def box18909_13_gram13_right : Option (Grid 12) := box18909_13_gram13_rightRows.map Grid.ofRows
private theorem box18909_13_gram13_right_eq : splitChild? row18909Orientation.signs box18909_13_gram13_run32 0 0 1 9 (38884366183486) true = box18909_13_gram13_right := by decide +kernel

private def box18909_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram13_left.bind (run row18909Orientation.signs 32 0x85638653653285919861324086ba85a9a6b8a8b642968695649563956195985342536532a891a691a971a671925140519841854132104296a195619561947193985392532153814365328591549153914391a97121303210))).map Grid.toRows)
private def box18909_13_gram14_run0 : Option (Grid 12) := box18909_13_gram14_run0Rows.map Grid.ofRows
private theorem box18909_13_gram14_run0_eq : (box18909_13_gram13_left.bind (run row18909Orientation.signs 32 0x85638653653285919861324086ba85a9a6b8a8b642968695649563956195985342536532a891a691a971a671925140519841854132104296a195619561947193985392532153814365328591549153914391a97121303210)) = box18909_13_gram14_run0 := by decide +kernel

private def box18909_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram14_run0.bind (run row18909Orientation.signs 12 0x85638653653285919861324086ba85a9a6b8a8b642968695))).map Grid.toRows)
private def box18909_13_gram14_run32 : Option (Grid 12) := box18909_13_gram14_run32Rows.map Grid.ofRows
private theorem box18909_13_gram14_run32_eq : (box18909_13_gram14_run0.bind (run row18909Orientation.signs 12 0x85638653653285919861324086ba85a9a6b8a8b642968695)) = box18909_13_gram14_run32 := by decide +kernel

private theorem box18909_13_gram14_run : box18909_13_gram13_left.bind (run row18909Orientation.signs 44 0x85638653653285919861324086ba85a9a6b8a8b642968695649563956195985342536532a891a691a971a671925140519841854132104296a195619561947193985392532153814365328591549153914391a97121303210) = box18909_13_gram14_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x85638653653285919861324086ba85a9a6b8a8b642968695649563956195985342536532a891a691a971a671925140519841854132104296a195619561947193985392532153814365328591549153914391a97121303210 box18909_13_gram14_run0_eq (box18909_13_gram14_run32_eq)

def box18909_13_gram14 : Tree 12 := .close 44 0x85638653653285919861324086ba85a9a6b8a8b642968695649563956195985342536532a891a691a971a671925140519841854132104296a195619561947193985392532153814365328591549153914391a97121303210
private theorem box18909_13_gram14_checked : box18909_13_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram14_run (by decide +kernel)

private def box18909_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram13_right.bind (run row18909Orientation.signs 5 0x31202196619561949253))).map Grid.toRows)
private def box18909_13_gram15_run0 : Option (Grid 12) := box18909_13_gram15_run0Rows.map Grid.ofRows
private theorem box18909_13_gram15_run0_eq : (box18909_13_gram13_right.bind (run row18909Orientation.signs 5 0x31202196619561949253)) = box18909_13_gram15_run0 := by decide +kernel

private theorem box18909_13_gram15_run : box18909_13_gram13_right.bind (run row18909Orientation.signs 5 0x31202196619561949253) = box18909_13_gram15_run0 :=
  box18909_13_gram15_run0_eq

def box18909_13_gram15 : Tree 12 := .close 5 0x31202196619561949253
private theorem box18909_13_gram15_checked : box18909_13_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram15_run (by decide +kernel)

def box18909_13_gram13 : Tree 12 := .split 37 0xa19521538143a9713210a195a971438021303210a1952153a971a1959853a97121303210a1958591a971a1959853a97140515031a195a965719321538143653285915391438021303210 1 9 (38884366183486) box18909_13_gram14 box18909_13_gram15
private theorem box18909_13_gram13_checked : box18909_13_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram13_run box18909_13_gram13_left_eq box18909_13_gram13_right_eq box18909_13_gram14_checked box18909_13_gram15_checked

def box18909_13_gram11 : Tree 12 := .split 10 0x2153814364536532321063952153653254915391 3 9 (-120256698519117) box18909_13_gram12 box18909_13_gram13
private theorem box18909_13_gram11_checked : box18909_13_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram11_run box18909_13_gram11_left_eq box18909_13_gram11_right_eq box18909_13_gram12_checked box18909_13_gram13_checked

private theorem box18909_13_gram16_run : box18909_13_gram10_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram10_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram10_right

private def box18909_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram10_right 0 0 3 9 (-120256698519117) false).map Grid.toRows)
private def box18909_13_gram16_left : Option (Grid 12) := box18909_13_gram16_leftRows.map Grid.ofRows
private theorem box18909_13_gram16_left_eq : splitChild? row18909Orientation.signs box18909_13_gram10_right 0 0 3 9 (-120256698519117) false = box18909_13_gram16_left := by decide +kernel

private def box18909_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram10_right 0 0 3 9 (-120256698519117) true).map Grid.toRows)
private def box18909_13_gram16_right : Option (Grid 12) := box18909_13_gram16_rightRows.map Grid.ofRows
private theorem box18909_13_gram16_right_eq : splitChild? row18909Orientation.signs box18909_13_gram10_right 0 0 3 9 (-120256698519117) true = box18909_13_gram16_right := by decide +kernel

private def box18909_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram16_left.bind (run row18909Orientation.signs 16 0xa195a9716395a1956195a971a19581436532a9716397a195a965719365325391))).map Grid.toRows)
private def box18909_13_gram17_run0 : Option (Grid 12) := box18909_13_gram17_run0Rows.map Grid.ofRows
private theorem box18909_13_gram17_run0_eq : (box18909_13_gram16_left.bind (run row18909Orientation.signs 16 0xa195a9716395a1956195a971a19581436532a9716397a195a965719365325391)) = box18909_13_gram17_run0 := by decide +kernel

private theorem box18909_13_gram17_run : box18909_13_gram16_left.bind (run row18909Orientation.signs 16 0xa195a9716395a1956195a971a19581436532a9716397a195a965719365325391) = box18909_13_gram17_run0 :=
  box18909_13_gram17_run0_eq

private def box18909_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram17_run0 0 0 1 9 (38884366183486) false).map Grid.toRows)
private def box18909_13_gram17_left : Option (Grid 12) := box18909_13_gram17_leftRows.map Grid.ofRows
private theorem box18909_13_gram17_left_eq : splitChild? row18909Orientation.signs box18909_13_gram17_run0 0 0 1 9 (38884366183486) false = box18909_13_gram17_left := by decide +kernel

private def box18909_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram17_run0 0 0 1 9 (38884366183486) true).map Grid.toRows)
private def box18909_13_gram17_right : Option (Grid 12) := box18909_13_gram17_rightRows.map Grid.ofRows
private theorem box18909_13_gram17_right_eq : splitChild? row18909Orientation.signs box18909_13_gram17_run0 0 0 1 9 (38884366183486) true = box18909_13_gram17_right := by decide +kernel

private def box18909_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram17_left.bind (run row18909Orientation.signs 30 0xb1966195b172b9a1b7a172a1a291a97121303210b198b9868695b195a1957193726321538543814365327691859154914391a9719251984198314380))).map Grid.toRows)
private def box18909_13_gram18_run0 : Option (Grid 12) := box18909_13_gram18_run0Rows.map Grid.ofRows
private theorem box18909_13_gram18_run0_eq : (box18909_13_gram17_left.bind (run row18909Orientation.signs 30 0xb1966195b172b9a1b7a172a1a291a97121303210b198b9868695b195a1957193726321538543814365327691859154914391a9719251984198314380)) = box18909_13_gram18_run0 := by decide +kernel

private theorem box18909_13_gram18_run : box18909_13_gram17_left.bind (run row18909Orientation.signs 30 0xb1966195b172b9a1b7a172a1a291a97121303210b198b9868695b195a1957193726321538543814365327691859154914391a9719251984198314380) = box18909_13_gram18_run0 :=
  box18909_13_gram18_run0_eq

def box18909_13_gram18 : Tree 12 := .close 30 0xb1966195b172b9a1b7a172a1a291a97121303210b198b9868695b195a1957193726321538543814365327691859154914391a9719251984198314380
private theorem box18909_13_gram18_checked : box18909_13_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram18_run (by decide +kernel)

private def box18909_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram17_right.bind (run row18909Orientation.signs 15 0x605265326591603150313210219663956195619464539253653254915391))).map Grid.toRows)
private def box18909_13_gram19_run0 : Option (Grid 12) := box18909_13_gram19_run0Rows.map Grid.ofRows
private theorem box18909_13_gram19_run0_eq : (box18909_13_gram17_right.bind (run row18909Orientation.signs 15 0x605265326591603150313210219663956195619464539253653254915391)) = box18909_13_gram19_run0 := by decide +kernel

private theorem box18909_13_gram19_run : box18909_13_gram17_right.bind (run row18909Orientation.signs 15 0x605265326591603150313210219663956195619464539253653254915391) = box18909_13_gram19_run0 :=
  box18909_13_gram19_run0_eq

def box18909_13_gram19 : Tree 12 := .close 15 0x605265326591603150313210219663956195619464539253653254915391
private theorem box18909_13_gram19_checked : box18909_13_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram19_run (by decide +kernel)

def box18909_13_gram17 : Tree 12 := .split 16 0xa195a9716395a1956195a971a19581436532a9716397a195a965719365325391 1 9 (38884366183486) box18909_13_gram18 box18909_13_gram19
private theorem box18909_13_gram17_checked : box18909_13_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram17_run box18909_13_gram17_left_eq box18909_13_gram17_right_eq box18909_13_gram18_checked box18909_13_gram19_checked

private def box18909_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram16_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a1957193))).map Grid.toRows)
private def box18909_13_gram20_run0 : Option (Grid 12) := box18909_13_gram20_run0Rows.map Grid.ofRows
private theorem box18909_13_gram20_run0_eq : (box18909_13_gram16_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a1957193)) = box18909_13_gram20_run0 := by decide +kernel

private theorem box18909_13_gram20_run : box18909_13_gram16_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a1957193) = box18909_13_gram20_run0 :=
  box18909_13_gram20_run0_eq

private def box18909_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram20_run0 0 0 1 9 (38884366183486) false).map Grid.toRows)
private def box18909_13_gram20_left : Option (Grid 12) := box18909_13_gram20_leftRows.map Grid.ofRows
private theorem box18909_13_gram20_left_eq : splitChild? row18909Orientation.signs box18909_13_gram20_run0 0 0 1 9 (38884366183486) false = box18909_13_gram20_left := by decide +kernel

private def box18909_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram20_run0 0 0 1 9 (38884366183486) true).map Grid.toRows)
private def box18909_13_gram20_right : Option (Grid 12) := box18909_13_gram20_rightRows.map Grid.ofRows
private theorem box18909_13_gram20_right_eq : splitChild? row18909Orientation.signs box18909_13_gram20_run0 0 0 1 9 (38884366183486) true = box18909_13_gram20_right := by decide +kernel

private def box18909_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram20_left.bind (run row18909Orientation.signs 32 0x61a9a6b86198a8b6a8958695a1959865814365324380321086ba5397a8b6869563952195653275a1a891a691a97192514051984185412130321092a5a19561957193215381436532549153914391a971a2519831))).map Grid.toRows)
private def box18909_13_gram21_run0 : Option (Grid 12) := box18909_13_gram21_run0Rows.map Grid.ofRows
private theorem box18909_13_gram21_run0_eq : (box18909_13_gram20_left.bind (run row18909Orientation.signs 32 0x61a9a6b86198a8b6a8958695a1959865814365324380321086ba5397a8b6869563952195653275a1a891a691a97192514051984185412130321092a5a19561957193215381436532549153914391a971a2519831)) = box18909_13_gram21_run0 := by decide +kernel

private def box18909_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram21_run0.bind (run row18909Orientation.signs 10 0x61a9a6b86198a8b6a8958695a195986581436532))).map Grid.toRows)
private def box18909_13_gram21_run32 : Option (Grid 12) := box18909_13_gram21_run32Rows.map Grid.ofRows
private theorem box18909_13_gram21_run32_eq : (box18909_13_gram21_run0.bind (run row18909Orientation.signs 10 0x61a9a6b86198a8b6a8958695a195986581436532)) = box18909_13_gram21_run32 := by decide +kernel

private theorem box18909_13_gram21_run : box18909_13_gram20_left.bind (run row18909Orientation.signs 42 0x61a9a6b86198a8b6a8958695a1959865814365324380321086ba5397a8b6869563952195653275a1a891a691a97192514051984185412130321092a5a19561957193215381436532549153914391a971a2519831) = box18909_13_gram21_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x61a9a6b86198a8b6a8958695a1959865814365324380321086ba5397a8b6869563952195653275a1a891a691a97192514051984185412130321092a5a19561957193215381436532549153914391a971a2519831 box18909_13_gram21_run0_eq (box18909_13_gram21_run32_eq)

def box18909_13_gram21 : Tree 12 := .close 42 0x61a9a6b86198a8b6a8958695a1959865814365324380321086ba5397a8b6869563952195653275a1a891a691a97192514051984185412130321092a5a19561957193215381436532549153914391a971a2519831
private theorem box18909_13_gram21_checked : box18909_13_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram21_run (by decide +kernel)

private def box18909_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram20_right.bind (run row18909Orientation.signs 18 0x615265326591632121303210219692a563956195619464536532549153914391a971a251))).map Grid.toRows)
private def box18909_13_gram22_run0 : Option (Grid 12) := box18909_13_gram22_run0Rows.map Grid.ofRows
private theorem box18909_13_gram22_run0_eq : (box18909_13_gram20_right.bind (run row18909Orientation.signs 18 0x615265326591632121303210219692a563956195619464536532549153914391a971a251)) = box18909_13_gram22_run0 := by decide +kernel

private theorem box18909_13_gram22_run : box18909_13_gram20_right.bind (run row18909Orientation.signs 18 0x615265326591632121303210219692a563956195619464536532549153914391a971a251) = box18909_13_gram22_run0 :=
  box18909_13_gram22_run0_eq

def box18909_13_gram22 : Tree 12 := .close 18 0x615265326591632121303210219692a563956195619464536532549153914391a971a251
private theorem box18909_13_gram22_checked : box18909_13_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram22_run (by decide +kernel)

def box18909_13_gram20 : Tree 12 := .split 8 0xa195a971a195a971a195a971a1957193 1 9 (38884366183486) box18909_13_gram21 box18909_13_gram22
private theorem box18909_13_gram20_checked : box18909_13_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram20_run box18909_13_gram20_left_eq box18909_13_gram20_right_eq box18909_13_gram21_checked box18909_13_gram22_checked

def box18909_13_gram16 : Tree 12 := .split 0 0x0 3 9 (-120256698519117) box18909_13_gram17 box18909_13_gram20
private theorem box18909_13_gram16_checked : box18909_13_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram16_run box18909_13_gram16_left_eq box18909_13_gram16_right_eq box18909_13_gram17_checked box18909_13_gram20_checked

def box18909_13_gram10 : Tree 12 := .split 11 0x76936395615265328541639061945491439190519831 5 9 (48864195302129) box18909_13_gram11 box18909_13_gram16
private theorem box18909_13_gram10_checked : box18909_13_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram10_run box18909_13_gram10_left_eq box18909_13_gram10_right_eq box18909_13_gram11_checked box18909_13_gram16_checked

private def box18909_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram9_right.bind (run row18909Orientation.signs 26 0x65326591639132102196639561956194645392536152653263919351639561946453653263902130321021535491539143919051))).map Grid.toRows)
private def box18909_13_gram23_run0 : Option (Grid 12) := box18909_13_gram23_run0Rows.map Grid.ofRows
private theorem box18909_13_gram23_run0_eq : (box18909_13_gram9_right.bind (run row18909Orientation.signs 26 0x65326591639132102196639561956194645392536152653263919351639561946453653263902130321021535491539143919051)) = box18909_13_gram23_run0 := by decide +kernel

private theorem box18909_13_gram23_run : box18909_13_gram9_right.bind (run row18909Orientation.signs 26 0x65326591639132102196639561956194645392536152653263919351639561946453653263902130321021535491539143919051) = box18909_13_gram23_run0 :=
  box18909_13_gram23_run0_eq

def box18909_13_gram23 : Tree 12 := .close 26 0x65326591639132102196639561956194645392536152653263919351639561946453653263902130321021535491539143919051
private theorem box18909_13_gram23_checked : box18909_13_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram23_run (by decide +kernel)

def box18909_13_gram9 : Tree 12 := .split 0 0x0 1 9 (50086440264644) box18909_13_gram10 box18909_13_gram23
private theorem box18909_13_gram9_checked : box18909_13_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram9_run box18909_13_gram9_left_eq box18909_13_gram9_right_eq box18909_13_gram10_checked box18909_13_gram23_checked

def box18909_13_gram7 : Tree 12 := .split 1 0x9351 3 9 (-138767934470195) box18909_13_gram8 box18909_13_gram9
private theorem box18909_13_gram7_checked : box18909_13_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram7_run box18909_13_gram7_left_eq box18909_13_gram7_right_eq box18909_13_gram8_checked box18909_13_gram9_checked

def box18909_13_gram3 : Tree 12 := .split 0 0x0 5 9 (28032179249857) box18909_13_gram4 box18909_13_gram7
private theorem box18909_13_gram3_checked : box18909_13_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram3_run box18909_13_gram3_left_eq box18909_13_gram3_right_eq box18909_13_gram4_checked box18909_13_gram7_checked

private def box18909_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram2_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_13_gram24_run0 : Option (Grid 12) := box18909_13_gram24_run0Rows.map Grid.ofRows
private theorem box18909_13_gram24_run0_eq : (box18909_13_gram2_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_13_gram24_run0 := by decide +kernel

private theorem box18909_13_gram24_run : box18909_13_gram2_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_13_gram24_run0 :=
  box18909_13_gram24_run0_eq

def box18909_13_gram24 : Tree 12 := .close 1 0x9531
private theorem box18909_13_gram24_checked : box18909_13_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram24_run (by decide +kernel)

def box18909_13_gram2 : Tree 12 := .split 2 0x63979531 1 9 (72490588426961) box18909_13_gram3 box18909_13_gram24
theorem box18909_13_gram2_checked : box18909_13_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram2_run box18909_13_gram2_left_eq box18909_13_gram2_right_eq box18909_13_gram3_checked box18909_13_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

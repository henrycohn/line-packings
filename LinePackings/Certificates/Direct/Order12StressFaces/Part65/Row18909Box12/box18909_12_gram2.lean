module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_12_gram2_run0 : Option (Grid 12) := box18909_12_gram2_run0Rows.map Grid.ofRows
private theorem box18909_12_gram2_run0_eq : (box18909_12_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_12_gram2_run0 := by decide +kernel

private theorem box18909_12_gram2_run : box18909_12_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_12_gram2_run0 :=
  box18909_12_gram2_run0_eq

private def box18909_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram2_run0 0 0 1 9 (71470052257974) false).map Grid.toRows)
private def box18909_12_gram2_left : Option (Grid 12) := box18909_12_gram2_leftRows.map Grid.ofRows
private theorem box18909_12_gram2_left_eq : splitChild? row18909Orientation.signs box18909_12_gram2_run0 0 0 1 9 (71470052257974) false = box18909_12_gram2_left := by decide +kernel

private def box18909_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram2_run0 0 0 1 9 (71470052257974) true).map Grid.toRows)
private def box18909_12_gram2_right : Option (Grid 12) := box18909_12_gram2_rightRows.map Grid.ofRows
private theorem box18909_12_gram2_right_eq : splitChild? row18909Orientation.signs box18909_12_gram2_run0 0 0 1 9 (71470052257974) true = box18909_12_gram2_right := by decide +kernel

private theorem box18909_12_gram3_run : box18909_12_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram2_left

private def box18909_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram2_left 0 0 5 9 (25996959709660) false).map Grid.toRows)
private def box18909_12_gram3_left : Option (Grid 12) := box18909_12_gram3_leftRows.map Grid.ofRows
private theorem box18909_12_gram3_left_eq : splitChild? row18909Orientation.signs box18909_12_gram2_left 0 0 5 9 (25996959709660) false = box18909_12_gram3_left := by decide +kernel

private def box18909_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram2_left 0 0 5 9 (25996959709660) true).map Grid.toRows)
private def box18909_12_gram3_right : Option (Grid 12) := box18909_12_gram3_rightRows.map Grid.ofRows
private theorem box18909_12_gram3_right_eq : splitChild? row18909Orientation.signs box18909_12_gram2_left 0 0 5 9 (25996959709660) true = box18909_12_gram3_right := by decide +kernel

private def box18909_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram3_left.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b986869576954395819598658594986521536532759153914251405185418231213032105496869585948193926398537653645392539153215365323210639521536532549153915431639021303210915321536052539143919351905185419031503121303210819391532153549153919351))).map Grid.toRows)
private def box18909_12_gram4_run0 : Option (Grid 12) := box18909_12_gram4_run0Rows.map Grid.ofRows
private theorem box18909_12_gram4_run0_eq : (box18909_12_gram3_left.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b986869576954395819598658594986521536532759153914251405185418231213032105496869585948193926398537653645392539153215365323210639521536532549153915431639021303210915321536052539143919351905185419031503121303210819391532153549153919351)) = box18909_12_gram4_run0 := by decide +kernel

private def box18909_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram4_run0.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b9868695769543958195986585949865215365327591539142514051854182312130321054968695859481939263985376536453))).map Grid.toRows)
private def box18909_12_gram4_run32 : Option (Grid 12) := box18909_12_gram4_run32Rows.map Grid.ofRows
private theorem box18909_12_gram4_run32_eq : (box18909_12_gram4_run0.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b9868695769543958195986585949865215365327591539142514051854182312130321054968695859481939263985376536453)) = box18909_12_gram4_run32 := by decide +kernel

private def box18909_12_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram4_run32.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b56265325391935140518541503143808240))).map Grid.toRows)
private def box18909_12_gram4_run64 : Option (Grid 12) := box18909_12_gram4_run64Rows.map Grid.ofRows
private theorem box18909_12_gram4_run64_eq : (box18909_12_gram4_run32.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b56265325391935140518541503143808240)) = box18909_12_gram4_run64 := by decide +kernel

private def box18909_12_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram4_run64.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b562805265328541503182402130))).map Grid.toRows)
private def box18909_12_gram4_run96 : Option (Grid 12) := box18909_12_gram4_run96Rows.map Grid.ofRows
private theorem box18909_12_gram4_run96_eq : (box18909_12_gram4_run64.bind (run row18909Orientation.signs 32 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b562805265328541503182402130)) = box18909_12_gram4_run96 := by decide +kernel

private def box18909_12_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram4_run96.bind (run row18909Orientation.signs 7 0x54325491958143214280852082b6))).map Grid.toRows)
private def box18909_12_gram4_run128 : Option (Grid 12) := box18909_12_gram4_run128Rows.map Grid.ofRows
private theorem box18909_12_gram4_run128_eq : (box18909_12_gram4_run96.bind (run row18909Orientation.signs 7 0x54325491958143214280852082b6)) = box18909_12_gram4_run128 := by decide +kernel

private theorem box18909_12_gram4_run : box18909_12_gram3_left.bind (run row18909Orientation.signs 135 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b986869576954395819598658594986521536532759153914251405185418231213032105496869585948193926398537653645392539153215365323210639521536532549153915431639021303210915321536052539143919351905185419031503121303210819391532153549153919351) = box18909_12_gram4_run128 :=
  run_from_eq row18909Orientation.signs 32 103 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b986869576954395819598658594986521536532759153914251405185418231213032105496869585948193926398537653645392539153215365323210639521536532549153915431639021303210915321536052539143919351905185419031503121303210819391532153549153919351 box18909_12_gram4_run0_eq (run_from_eq row18909Orientation.signs 32 71 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b9868695769543958195986585949865215365327591539142514051854182312130321054968695859481939263985376536453 box18909_12_gram4_run32_eq (run_from_eq row18909Orientation.signs 32 39 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b56265325391935140518541503143808240 box18909_12_gram4_run64_eq (run_from_eq row18909Orientation.signs 32 7 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b562805265328541503182402130 box18909_12_gram4_run96_eq (box18909_12_gram4_run128_eq))))

def box18909_12_gram4 : Tree 12 := .close 135 0x54325491958143214280852082b6819598659853865380526532854185203210b29882b65496b296b9869276639581959865b265726398538653925382532153b56280526532854150318240213085203210b59882b65496b2964296b9869276869576956495639581959865b2658594759372639253425391532153b5626532539193514051854150314380824021303210b5985496b2964296b986869576954395819598658594986521536532759153914251405185418231213032105496869585948193926398537653645392539153215365323210639521536532549153915431639021303210915321536052539143919351905185419031503121303210819391532153549153919351
private theorem box18909_12_gram4_checked : box18909_12_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram4_run (by decide +kernel)

private theorem box18909_12_gram5_run : box18909_12_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram3_right

private def box18909_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram3_right 0 0 3 9 (-138871648460440) false).map Grid.toRows)
private def box18909_12_gram5_left : Option (Grid 12) := box18909_12_gram5_leftRows.map Grid.ofRows
private theorem box18909_12_gram5_left_eq : splitChild? row18909Orientation.signs box18909_12_gram3_right 0 0 3 9 (-138871648460440) false = box18909_12_gram5_left := by decide +kernel

private def box18909_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram3_right 0 0 3 9 (-138871648460440) true).map Grid.toRows)
private def box18909_12_gram5_right : Option (Grid 12) := box18909_12_gram5_rightRows.map Grid.ofRows
private theorem box18909_12_gram5_right_eq : splitChild? row18909Orientation.signs box18909_12_gram3_right 0 0 3 9 (-138871648460440) true = box18909_12_gram5_right := by decide +kernel

private def box18909_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram5_left.bind (run row18909Orientation.signs 32 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b18498536532859153919351903163909130213032109853215360526032859153919351903180315031913021303210b498639781939083215353919351983195319031))).map Grid.toRows)
private def box18909_12_gram6_run0 : Option (Grid 12) := box18909_12_gram6_run0Rows.map Grid.ofRows
private theorem box18909_12_gram6_run0_eq : (box18909_12_gram5_left.bind (run row18909Orientation.signs 32 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b18498536532859153919351903163909130213032109853215360526032859153919351903180315031913021303210b498639781939083215353919351983195319031)) = box18909_12_gram6_run0 := by decide +kernel

private def box18909_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram6_run0.bind (run row18909Orientation.signs 32 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b1849853))).map Grid.toRows)
private def box18909_12_gram6_run32 : Option (Grid 12) := box18909_12_gram6_run32Rows.map Grid.ofRows
private theorem box18909_12_gram6_run32_eq : (box18909_12_gram6_run0.bind (run row18909Orientation.signs 32 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b1849853)) = box18909_12_gram6_run32 := by decide +kernel

private def box18909_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram6_run32.bind (run row18909Orientation.signs 17 0x953153105082852082b686959853825365328591503191303210b29882b686956395))).map Grid.toRows)
private def box18909_12_gram6_run64 : Option (Grid 12) := box18909_12_gram6_run64Rows.map Grid.ofRows
private theorem box18909_12_gram6_run64_eq : (box18909_12_gram6_run32.bind (run row18909Orientation.signs 17 0x953153105082852082b686959853825365328591503191303210b29882b686956395)) = box18909_12_gram6_run64 := by decide +kernel

private theorem box18909_12_gram6_run : box18909_12_gram5_left.bind (run row18909Orientation.signs 81 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b18498536532859153919351903163909130213032109853215360526032859153919351903180315031913021303210b498639781939083215353919351983195319031) = box18909_12_gram6_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b18498536532859153919351903163909130213032109853215360526032859153919351903180315031913021303210b498639781939083215353919351983195319031 box18909_12_gram6_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b1849853 box18909_12_gram6_run32_eq (box18909_12_gram6_run64_eq))

def box18909_12_gram6 : Tree 12 := .close 81 0x953153105082852082b686959853825365328591503191303210b29882b68695639598532153653285915391b291b96193519031913021303210b198b9868695639561956194985392538253215361526532859153919351903191306395b18498536532859153919351903163909130213032109853215360526032859153919351903180315031913021303210b498639781939083215353919351983195319031
private theorem box18909_12_gram6_checked : box18909_12_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram6_run (by decide +kernel)

private theorem box18909_12_gram7_run : box18909_12_gram5_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram5_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram5_right

private def box18909_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram5_right 0 0 1 9 (49029106871216) false).map Grid.toRows)
private def box18909_12_gram7_left : Option (Grid 12) := box18909_12_gram7_leftRows.map Grid.ofRows
private theorem box18909_12_gram7_left_eq : splitChild? row18909Orientation.signs box18909_12_gram5_right 0 0 1 9 (49029106871216) false = box18909_12_gram7_left := by decide +kernel

private def box18909_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram5_right 0 0 1 9 (49029106871216) true).map Grid.toRows)
private def box18909_12_gram7_right : Option (Grid 12) := box18909_12_gram7_rightRows.map Grid.ofRows
private theorem box18909_12_gram7_right_eq : splitChild? row18909Orientation.signs box18909_12_gram5_right 0 0 1 9 (49029106871216) true = box18909_12_gram7_right := by decide +kernel

private def box18909_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram7_left.bind (run row18909Orientation.signs 10 0x7693639561526532854163906194549143919051))).map Grid.toRows)
private def box18909_12_gram8_run0 : Option (Grid 12) := box18909_12_gram8_run0Rows.map Grid.ofRows
private theorem box18909_12_gram8_run0_eq : (box18909_12_gram7_left.bind (run row18909Orientation.signs 10 0x7693639561526532854163906194549143919051)) = box18909_12_gram8_run0 := by decide +kernel

private theorem box18909_12_gram8_run : box18909_12_gram7_left.bind (run row18909Orientation.signs 10 0x7693639561526532854163906194549143919051) = box18909_12_gram8_run0 :=
  box18909_12_gram8_run0_eq

private def box18909_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram8_run0 0 0 5 9 (47126010655761) false).map Grid.toRows)
private def box18909_12_gram8_left : Option (Grid 12) := box18909_12_gram8_leftRows.map Grid.ofRows
private theorem box18909_12_gram8_left_eq : splitChild? row18909Orientation.signs box18909_12_gram8_run0 0 0 5 9 (47126010655761) false = box18909_12_gram8_left := by decide +kernel

private def box18909_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram8_run0 0 0 5 9 (47126010655761) true).map Grid.toRows)
private def box18909_12_gram8_right : Option (Grid 12) := box18909_12_gram8_rightRows.map Grid.ofRows
private theorem box18909_12_gram8_right_eq : splitChild? row18909Orientation.signs box18909_12_gram8_run0 0 0 5 9 (47126010655761) true = box18909_12_gram8_right := by decide +kernel

private def box18909_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram8_left.bind (run row18909Orientation.signs 15 0x549621538143653264534051503121303210639521536532759154915391))).map Grid.toRows)
private def box18909_12_gram9_run0 : Option (Grid 12) := box18909_12_gram9_run0Rows.map Grid.ofRows
private theorem box18909_12_gram9_run0_eq : (box18909_12_gram8_left.bind (run row18909Orientation.signs 15 0x549621538143653264534051503121303210639521536532759154915391)) = box18909_12_gram9_run0 := by decide +kernel

private theorem box18909_12_gram9_run : box18909_12_gram8_left.bind (run row18909Orientation.signs 15 0x549621538143653264534051503121303210639521536532759154915391) = box18909_12_gram9_run0 :=
  box18909_12_gram9_run0_eq

private def box18909_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram9_run0 0 0 3 9 (-120157733964443) false).map Grid.toRows)
private def box18909_12_gram9_left : Option (Grid 12) := box18909_12_gram9_leftRows.map Grid.ofRows
private theorem box18909_12_gram9_left_eq : splitChild? row18909Orientation.signs box18909_12_gram9_run0 0 0 3 9 (-120157733964443) false = box18909_12_gram9_left := by decide +kernel

private def box18909_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram9_run0 0 0 3 9 (-120157733964443) true).map Grid.toRows)
private def box18909_12_gram9_right : Option (Grid 12) := box18909_12_gram9_rightRows.map Grid.ofRows
private theorem box18909_12_gram9_right_eq : splitChild? row18909Orientation.signs box18909_12_gram9_run0 0 0 3 9 (-120157733964443) true = box18909_12_gram9_right := by decide +kernel

private def box18909_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram9_left.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562653285914051854143803210b598639754964296b986869576956495639561957593985321538543814365328591539143914051983182319031438021303210))).map Grid.toRows)
private def box18909_12_gram10_run0 : Option (Grid 12) := box18909_12_gram10_run0Rows.map Grid.ofRows
private theorem box18909_12_gram10_run0_eq : (box18909_12_gram9_left.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562653285914051854143803210b598639754964296b986869576956495639561957593985321538543814365328591539143914051983182319031438021303210)) = box18909_12_gram10_run0 := by decide +kernel

private def box18909_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram10_run0.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562))).map Grid.toRows)
private def box18909_12_gram10_run32 : Option (Grid 12) := box18909_12_gram10_run32Rows.map Grid.ofRows
private theorem box18909_12_gram10_run32_eq : (box18909_12_gram10_run0.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562)) = box18909_12_gram10_run32 := by decide +kernel

private def box18909_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram10_run32.bind (run row18909Orientation.signs 14 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865))).map Grid.toRows)
private def box18909_12_gram10_run64 : Option (Grid 12) := box18909_12_gram10_run64Rows.map Grid.ofRows
private theorem box18909_12_gram10_run64_eq : (box18909_12_gram10_run32.bind (run row18909Orientation.signs 14 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865)) = box18909_12_gram10_run64 := by decide +kernel

private theorem box18909_12_gram10_run : box18909_12_gram9_left.bind (run row18909Orientation.signs 78 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562653285914051854143803210b598639754964296b986869576956495639561957593985321538543814365328591539143914051983182319031438021303210) = box18909_12_gram10_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562653285914051854143803210b598639754964296b986869576956495639561957593985321538543814365328591539143914051983182319031438021303210 box18909_12_gram10_run0_eq (run_from_eq row18909Orientation.signs 32 14 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562 box18909_12_gram10_run32_eq (box18909_12_gram10_run64_eq))

def box18909_12_gram10 : Tree 12 := .close 78 0xb9a1a971b92192802130b19898b682b68695a1958195a975b9659865b265b5837563b1637163b562b362853265328591759185413240b29882b654964296b986869576956495639561959865b265756392637163925382534253b562653285914051854143803210b598639754964296b986869576956495639561957593985321538543814365328591539143914051983182319031438021303210
private theorem box18909_12_gram10_checked : box18909_12_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram10_run (by decide +kernel)

private def box18909_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram9_right.bind (run row18909Orientation.signs 13 0xa19598532153a971854121303210a195a971a195a97575937193))).map Grid.toRows)
private def box18909_12_gram11_run0 : Option (Grid 12) := box18909_12_gram11_run0Rows.map Grid.ofRows
private theorem box18909_12_gram11_run0_eq : (box18909_12_gram9_right.bind (run row18909Orientation.signs 13 0xa19598532153a971854121303210a195a971a195a97575937193)) = box18909_12_gram11_run0 := by decide +kernel

private theorem box18909_12_gram11_run : box18909_12_gram9_right.bind (run row18909Orientation.signs 13 0xa19598532153a971854121303210a195a971a195a97575937193) = box18909_12_gram11_run0 :=
  box18909_12_gram11_run0_eq

private def box18909_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram11_run0 0 0 1 9 (37808634177837) false).map Grid.toRows)
private def box18909_12_gram11_left : Option (Grid 12) := box18909_12_gram11_leftRows.map Grid.ofRows
private theorem box18909_12_gram11_left_eq : splitChild? row18909Orientation.signs box18909_12_gram11_run0 0 0 1 9 (37808634177837) false = box18909_12_gram11_left := by decide +kernel

private def box18909_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram11_run0 0 0 1 9 (37808634177837) true).map Grid.toRows)
private def box18909_12_gram11_right : Option (Grid 12) := box18909_12_gram11_rightRows.map Grid.ofRows
private theorem box18909_12_gram11_right_eq : splitChild? row18909Orientation.signs box18909_12_gram11_run0 0 0 1 9 (37808634177837) true = box18909_12_gram11_right := by decide +kernel

private def box18909_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram11_left.bind (run row18909Orientation.signs 30 0x86baa6b8a8b6869598656532a891a691a971a6719841854132108695a19561956194719398532153814365328591549153914391a971438021303210))).map Grid.toRows)
private def box18909_12_gram12_run0 : Option (Grid 12) := box18909_12_gram12_run0Rows.map Grid.ofRows
private theorem box18909_12_gram12_run0_eq : (box18909_12_gram11_left.bind (run row18909Orientation.signs 30 0x86baa6b8a8b6869598656532a891a691a971a6719841854132108695a19561956194719398532153814365328591549153914391a971438021303210)) = box18909_12_gram12_run0 := by decide +kernel

private theorem box18909_12_gram12_run : box18909_12_gram11_left.bind (run row18909Orientation.signs 30 0x86baa6b8a8b6869598656532a891a691a971a6719841854132108695a19561956194719398532153814365328591549153914391a971438021303210) = box18909_12_gram12_run0 :=
  box18909_12_gram12_run0_eq

def box18909_12_gram12 : Tree 12 := .close 30 0x86baa6b8a8b6869598656532a891a691a971a6719841854132108695a19561956194719398532153814365328591549153914391a971438021303210
private theorem box18909_12_gram12_checked : box18909_12_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram12_run (by decide +kernel)

private def box18909_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram11_right.bind (run row18909Orientation.signs 5 0x31202196619561949253))).map Grid.toRows)
private def box18909_12_gram13_run0 : Option (Grid 12) := box18909_12_gram13_run0Rows.map Grid.ofRows
private theorem box18909_12_gram13_run0_eq : (box18909_12_gram11_right.bind (run row18909Orientation.signs 5 0x31202196619561949253)) = box18909_12_gram13_run0 := by decide +kernel

private theorem box18909_12_gram13_run : box18909_12_gram11_right.bind (run row18909Orientation.signs 5 0x31202196619561949253) = box18909_12_gram13_run0 :=
  box18909_12_gram13_run0_eq

def box18909_12_gram13 : Tree 12 := .close 5 0x31202196619561949253
private theorem box18909_12_gram13_checked : box18909_12_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram13_run (by decide +kernel)

def box18909_12_gram11 : Tree 12 := .split 13 0xa19598532153a971854121303210a195a971a195a97575937193 1 9 (37808634177837) box18909_12_gram12 box18909_12_gram13
private theorem box18909_12_gram11_checked : box18909_12_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram11_run box18909_12_gram11_left_eq box18909_12_gram11_right_eq box18909_12_gram12_checked box18909_12_gram13_checked

def box18909_12_gram9 : Tree 12 := .split 15 0x549621538143653264534051503121303210639521536532759154915391 3 9 (-120157733964443) box18909_12_gram10 box18909_12_gram11
private theorem box18909_12_gram9_checked : box18909_12_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram9_run box18909_12_gram9_left_eq box18909_12_gram9_right_eq box18909_12_gram10_checked box18909_12_gram11_checked

private def box18909_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram8_right.bind (run row18909Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18909_12_gram14_run0 : Option (Grid 12) := box18909_12_gram14_run0Rows.map Grid.ofRows
private theorem box18909_12_gram14_run0_eq : (box18909_12_gram8_right.bind (run row18909Orientation.signs 1 0x8143)) = box18909_12_gram14_run0 := by decide +kernel

private theorem box18909_12_gram14_run : box18909_12_gram8_right.bind (run row18909Orientation.signs 1 0x8143) = box18909_12_gram14_run0 :=
  box18909_12_gram14_run0_eq

private def box18909_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram14_run0 0 0 3 9 (-120157733964443) false).map Grid.toRows)
private def box18909_12_gram14_left : Option (Grid 12) := box18909_12_gram14_leftRows.map Grid.ofRows
private theorem box18909_12_gram14_left_eq : splitChild? row18909Orientation.signs box18909_12_gram14_run0 0 0 3 9 (-120157733964443) false = box18909_12_gram14_left := by decide +kernel

private def box18909_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram14_run0 0 0 3 9 (-120157733964443) true).map Grid.toRows)
private def box18909_12_gram14_right : Option (Grid 12) := box18909_12_gram14_rightRows.map Grid.ofRows
private theorem box18909_12_gram14_right_eq : splitChild? row18909Orientation.signs box18909_12_gram14_run0 0 0 3 9 (-120157733964443) true = box18909_12_gram14_right := by decide +kernel

private def box18909_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram14_left.bind (run row18909Orientation.signs 32 0x639572632153653221303210539772a57695a19575932153653275a1a971a2715397a195726375a1a97176956395a195653275a1a971a195a971a195a971a19575937691a9716397a1957193))).map Grid.toRows)
private def box18909_12_gram15_run0 : Option (Grid 12) := box18909_12_gram15_run0Rows.map Grid.ofRows
private theorem box18909_12_gram15_run0_eq : (box18909_12_gram14_left.bind (run row18909Orientation.signs 32 0x639572632153653221303210539772a57695a19575932153653275a1a971a2715397a195726375a1a97176956395a195653275a1a971a195a971a195a971a19575937691a9716397a1957193)) = box18909_12_gram15_run0 := by decide +kernel

private def box18909_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram15_run0.bind (run row18909Orientation.signs 6 0x639572632153653221303210))).map Grid.toRows)
private def box18909_12_gram15_run32 : Option (Grid 12) := box18909_12_gram15_run32Rows.map Grid.ofRows
private theorem box18909_12_gram15_run32_eq : (box18909_12_gram15_run0.bind (run row18909Orientation.signs 6 0x639572632153653221303210)) = box18909_12_gram15_run32 := by decide +kernel

private theorem box18909_12_gram15_run : box18909_12_gram14_left.bind (run row18909Orientation.signs 38 0x639572632153653221303210539772a57695a19575932153653275a1a971a2715397a195726375a1a97176956395a195653275a1a971a195a971a195a971a19575937691a9716397a1957193) = box18909_12_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x639572632153653221303210539772a57695a19575932153653275a1a971a2715397a195726375a1a97176956395a195653275a1a971a195a971a195a971a19575937691a9716397a1957193 box18909_12_gram15_run0_eq (box18909_12_gram15_run32_eq)

private def box18909_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram15_run32 0 0 1 9 (37808634177837) false).map Grid.toRows)
private def box18909_12_gram15_left : Option (Grid 12) := box18909_12_gram15_leftRows.map Grid.ofRows
private theorem box18909_12_gram15_left_eq : splitChild? row18909Orientation.signs box18909_12_gram15_run32 0 0 1 9 (37808634177837) false = box18909_12_gram15_left := by decide +kernel

private def box18909_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram15_run32 0 0 1 9 (37808634177837) true).map Grid.toRows)
private def box18909_12_gram15_right : Option (Grid 12) := box18909_12_gram15_rightRows.map Grid.ofRows
private theorem box18909_12_gram15_right_eq : splitChild? row18909Orientation.signs box18909_12_gram15_run32 0 0 1 9 (37808634177837) true = box18909_12_gram15_right := by decide +kernel

private def box18909_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram15_left.bind (run row18909Orientation.signs 32 0xb176b172b7a172a17691a291a97161baa6b8b198a8b6b9868695b195a19561956194719392637263854381436532a891a691859154914391a9719841983121303210))).map Grid.toRows)
private def box18909_12_gram16_run0 : Option (Grid 12) := box18909_12_gram16_run0Rows.map Grid.ofRows
private theorem box18909_12_gram16_run0_eq : (box18909_12_gram15_left.bind (run row18909Orientation.signs 32 0xb176b172b7a172a17691a291a97161baa6b8b198a8b6b9868695b195a19561956194719392637263854381436532a891a691859154914391a9719841983121303210)) = box18909_12_gram16_run0 := by decide +kernel

private def box18909_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram16_run0.bind (run row18909Orientation.signs 1 0xb176))).map Grid.toRows)
private def box18909_12_gram16_run32 : Option (Grid 12) := box18909_12_gram16_run32Rows.map Grid.ofRows
private theorem box18909_12_gram16_run32_eq : (box18909_12_gram16_run0.bind (run row18909Orientation.signs 1 0xb176)) = box18909_12_gram16_run32 := by decide +kernel

private theorem box18909_12_gram16_run : box18909_12_gram15_left.bind (run row18909Orientation.signs 33 0xb176b172b7a172a17691a291a97161baa6b8b198a8b6b9868695b195a19561956194719392637263854381436532a891a691859154914391a9719841983121303210) = box18909_12_gram16_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xb176b172b7a172a17691a291a97161baa6b8b198a8b6b9868695b195a19561956194719392637263854381436532a891a691859154914391a9719841983121303210 box18909_12_gram16_run0_eq (box18909_12_gram16_run32_eq)

def box18909_12_gram16 : Tree 12 := .close 33 0xb176b172b7a172a17691a291a97161baa6b8b198a8b6b9868695b195a19561956194719392637263854381436532a891a691859154914391a9719841983121303210
private theorem box18909_12_gram16_checked : box18909_12_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram16_run (by decide +kernel)

private def box18909_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram15_right.bind (run row18909Orientation.signs 16 0x6532659163913210219692a5639561956194645365325391a971a27121303210))).map Grid.toRows)
private def box18909_12_gram17_run0 : Option (Grid 12) := box18909_12_gram17_run0Rows.map Grid.ofRows
private theorem box18909_12_gram17_run0_eq : (box18909_12_gram15_right.bind (run row18909Orientation.signs 16 0x6532659163913210219692a5639561956194645365325391a971a27121303210)) = box18909_12_gram17_run0 := by decide +kernel

private theorem box18909_12_gram17_run : box18909_12_gram15_right.bind (run row18909Orientation.signs 16 0x6532659163913210219692a5639561956194645365325391a971a27121303210) = box18909_12_gram17_run0 :=
  box18909_12_gram17_run0_eq

def box18909_12_gram17 : Tree 12 := .close 16 0x6532659163913210219692a5639561956194645365325391a971a27121303210
private theorem box18909_12_gram17_checked : box18909_12_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram17_run (by decide +kernel)

def box18909_12_gram15 : Tree 12 := .split 38 0x639572632153653221303210539772a57695a19575932153653275a1a971a2715397a195726375a1a97176956395a195653275a1a971a195a971a195a971a19575937691a9716397a1957193 1 9 (37808634177837) box18909_12_gram16 box18909_12_gram17
private theorem box18909_12_gram15_checked : box18909_12_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram15_run box18909_12_gram15_left_eq box18909_12_gram15_right_eq box18909_12_gram16_checked box18909_12_gram17_checked

private def box18909_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram14_right.bind (run row18909Orientation.signs 15 0x21535397a1956195653275a1a971a195a971a195a971a195a971a1957193))).map Grid.toRows)
private def box18909_12_gram18_run0 : Option (Grid 12) := box18909_12_gram18_run0Rows.map Grid.ofRows
private theorem box18909_12_gram18_run0_eq : (box18909_12_gram14_right.bind (run row18909Orientation.signs 15 0x21535397a1956195653275a1a971a195a971a195a971a195a971a1957193)) = box18909_12_gram18_run0 := by decide +kernel

private theorem box18909_12_gram18_run : box18909_12_gram14_right.bind (run row18909Orientation.signs 15 0x21535397a1956195653275a1a971a195a971a195a971a195a971a1957193) = box18909_12_gram18_run0 :=
  box18909_12_gram18_run0_eq

private def box18909_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram18_run0 0 0 1 9 (37808634177837) false).map Grid.toRows)
private def box18909_12_gram18_left : Option (Grid 12) := box18909_12_gram18_leftRows.map Grid.ofRows
private theorem box18909_12_gram18_left_eq : splitChild? row18909Orientation.signs box18909_12_gram18_run0 0 0 1 9 (37808634177837) false = box18909_12_gram18_left := by decide +kernel

private def box18909_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram18_run0 0 0 1 9 (37808634177837) true).map Grid.toRows)
private def box18909_12_gram18_right : Option (Grid 12) := box18909_12_gram18_rightRows.map Grid.ofRows
private theorem box18909_12_gram18_right_eq : splitChild? row18909Orientation.signs box18909_12_gram18_run0 0 0 1 9 (37808634177837) true = box18909_12_gram18_right := by decide +kernel

private def box18909_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram18_left.bind (run row18909Orientation.signs 32 0x85636532321086baa6b85397a8b6869563952195653275a1a891a691a9719251984185412130321086baa8b692a58695a1956195619471932153854381436532a891a6918591549153914391a971a2519841983121303210))).map Grid.toRows)
private def box18909_12_gram19_run0 : Option (Grid 12) := box18909_12_gram19_run0Rows.map Grid.ofRows
private theorem box18909_12_gram19_run0_eq : (box18909_12_gram18_left.bind (run row18909Orientation.signs 32 0x85636532321086baa6b85397a8b6869563952195653275a1a891a691a9719251984185412130321086baa8b692a58695a1956195619471932153854381436532a891a6918591549153914391a971a2519841983121303210)) = box18909_12_gram19_run0 := by decide +kernel

private def box18909_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram19_run0.bind (run row18909Orientation.signs 12 0x85636532321086baa6b85397a8b6869563952195653275a1))).map Grid.toRows)
private def box18909_12_gram19_run32 : Option (Grid 12) := box18909_12_gram19_run32Rows.map Grid.ofRows
private theorem box18909_12_gram19_run32_eq : (box18909_12_gram19_run0.bind (run row18909Orientation.signs 12 0x85636532321086baa6b85397a8b6869563952195653275a1)) = box18909_12_gram19_run32 := by decide +kernel

private theorem box18909_12_gram19_run : box18909_12_gram18_left.bind (run row18909Orientation.signs 44 0x85636532321086baa6b85397a8b6869563952195653275a1a891a691a9719251984185412130321086baa8b692a58695a1956195619471932153854381436532a891a6918591549153914391a971a2519841983121303210) = box18909_12_gram19_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x85636532321086baa6b85397a8b6869563952195653275a1a891a691a9719251984185412130321086baa8b692a58695a1956195619471932153854381436532a891a6918591549153914391a971a2519841983121303210 box18909_12_gram19_run0_eq (box18909_12_gram19_run32_eq)

def box18909_12_gram19 : Tree 12 := .close 44 0x85636532321086baa6b85397a8b6869563952195653275a1a891a691a9719251984185412130321086baa8b692a58695a1956195619471932153854381436532a891a6918591549153914391a971a2519841983121303210
private theorem box18909_12_gram19_checked : box18909_12_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram19_run (by decide +kernel)

private def box18909_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram18_right.bind (run row18909Orientation.signs 17 0x653265916321532121303210219692a56395619561946453653254915391a971a251))).map Grid.toRows)
private def box18909_12_gram20_run0 : Option (Grid 12) := box18909_12_gram20_run0Rows.map Grid.ofRows
private theorem box18909_12_gram20_run0_eq : (box18909_12_gram18_right.bind (run row18909Orientation.signs 17 0x653265916321532121303210219692a56395619561946453653254915391a971a251)) = box18909_12_gram20_run0 := by decide +kernel

private theorem box18909_12_gram20_run : box18909_12_gram18_right.bind (run row18909Orientation.signs 17 0x653265916321532121303210219692a56395619561946453653254915391a971a251) = box18909_12_gram20_run0 :=
  box18909_12_gram20_run0_eq

def box18909_12_gram20 : Tree 12 := .close 17 0x653265916321532121303210219692a56395619561946453653254915391a971a251
private theorem box18909_12_gram20_checked : box18909_12_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram20_run (by decide +kernel)

def box18909_12_gram18 : Tree 12 := .split 15 0x21535397a1956195653275a1a971a195a971a195a971a195a971a1957193 1 9 (37808634177837) box18909_12_gram19 box18909_12_gram20
private theorem box18909_12_gram18_checked : box18909_12_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram18_run box18909_12_gram18_left_eq box18909_12_gram18_right_eq box18909_12_gram19_checked box18909_12_gram20_checked

def box18909_12_gram14 : Tree 12 := .split 1 0x8143 3 9 (-120157733964443) box18909_12_gram15 box18909_12_gram18
private theorem box18909_12_gram14_checked : box18909_12_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram14_run box18909_12_gram14_left_eq box18909_12_gram14_right_eq box18909_12_gram15_checked box18909_12_gram18_checked

def box18909_12_gram8 : Tree 12 := .split 10 0x7693639561526532854163906194549143919051 5 9 (47126010655761) box18909_12_gram9 box18909_12_gram14
private theorem box18909_12_gram8_checked : box18909_12_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram8_run box18909_12_gram8_left_eq box18909_12_gram8_right_eq box18909_12_gram9_checked box18909_12_gram14_checked

private def box18909_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram7_right.bind (run row18909Orientation.signs 30 0x631063956195916561946453605265326591639150313210219663956195619464539253615265325391935143515431639054915391439190519031))).map Grid.toRows)
private def box18909_12_gram21_run0 : Option (Grid 12) := box18909_12_gram21_run0Rows.map Grid.ofRows
private theorem box18909_12_gram21_run0_eq : (box18909_12_gram7_right.bind (run row18909Orientation.signs 30 0x631063956195916561946453605265326591639150313210219663956195619464539253615265325391935143515431639054915391439190519031)) = box18909_12_gram21_run0 := by decide +kernel

private theorem box18909_12_gram21_run : box18909_12_gram7_right.bind (run row18909Orientation.signs 30 0x631063956195916561946453605265326591639150313210219663956195619464539253615265325391935143515431639054915391439190519031) = box18909_12_gram21_run0 :=
  box18909_12_gram21_run0_eq

def box18909_12_gram21 : Tree 12 := .close 30 0x631063956195916561946453605265326591639150313210219663956195619464539253615265325391935143515431639054915391439190519031
private theorem box18909_12_gram21_checked : box18909_12_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram21_run (by decide +kernel)

def box18909_12_gram7 : Tree 12 := .split 0 0x0 1 9 (49029106871216) box18909_12_gram8 box18909_12_gram21
private theorem box18909_12_gram7_checked : box18909_12_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram7_run box18909_12_gram7_left_eq box18909_12_gram7_right_eq box18909_12_gram8_checked box18909_12_gram21_checked

def box18909_12_gram5 : Tree 12 := .split 0 0x0 3 9 (-138871648460440) box18909_12_gram6 box18909_12_gram7
private theorem box18909_12_gram5_checked : box18909_12_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram5_run box18909_12_gram5_left_eq box18909_12_gram5_right_eq box18909_12_gram6_checked box18909_12_gram7_checked

def box18909_12_gram3 : Tree 12 := .split 0 0x0 5 9 (25996959709660) box18909_12_gram4 box18909_12_gram5
private theorem box18909_12_gram3_checked : box18909_12_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram3_run box18909_12_gram3_left_eq box18909_12_gram3_right_eq box18909_12_gram4_checked box18909_12_gram5_checked

private def box18909_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram2_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_12_gram22_run0 : Option (Grid 12) := box18909_12_gram22_run0Rows.map Grid.ofRows
private theorem box18909_12_gram22_run0_eq : (box18909_12_gram2_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_12_gram22_run0 := by decide +kernel

private theorem box18909_12_gram22_run : box18909_12_gram2_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_12_gram22_run0 :=
  box18909_12_gram22_run0_eq

def box18909_12_gram22 : Tree 12 := .close 1 0x9531
private theorem box18909_12_gram22_checked : box18909_12_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram22_run (by decide +kernel)

def box18909_12_gram2 : Tree 12 := .split 2 0x63979531 1 9 (71470052257974) box18909_12_gram3 box18909_12_gram22
theorem box18909_12_gram2_checked : box18909_12_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram2_run box18909_12_gram2_left_eq box18909_12_gram2_right_eq box18909_12_gram3_checked box18909_12_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

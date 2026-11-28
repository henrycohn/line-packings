module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram836_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351))).map Grid.toRows)
private def box27686_8_gram880_run0 : Option (Grid 12) := box27686_8_gram880_run0Rows.map Grid.ofRows
private theorem box27686_8_gram880_run0_eq : (box27686_8_gram836_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351)) = box27686_8_gram880_run0 := by decide +kernel

private theorem box27686_8_gram880_run : box27686_8_gram836_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351) = box27686_8_gram880_run0 :=
  box27686_8_gram880_run0_eq

private def box27686_8_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram880_run0 0 0 3 7 (84958179441322) false).map Grid.toRows)
private def box27686_8_gram880_left : Option (Grid 12) := box27686_8_gram880_leftRows.map Grid.ofRows
private theorem box27686_8_gram880_left_eq : splitChild? row27686Orientation.signs box27686_8_gram880_run0 0 0 3 7 (84958179441322) false = box27686_8_gram880_left := by decide +kernel

private def box27686_8_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram880_run0 0 0 3 7 (84958179441322) true).map Grid.toRows)
private def box27686_8_gram880_right : Option (Grid 12) := box27686_8_gram880_rightRows.map Grid.ofRows
private theorem box27686_8_gram880_right_eq : splitChild? row27686Orientation.signs box27686_8_gram880_run0 0 0 3 7 (84958179441322) true = box27686_8_gram880_right := by decide +kernel

private def box27686_8_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram880_left.bind (run row27686Orientation.signs 3 0x9541543143a7))).map Grid.toRows)
private def box27686_8_gram881_run0 : Option (Grid 12) := box27686_8_gram881_run0Rows.map Grid.ofRows
private theorem box27686_8_gram881_run0_eq : (box27686_8_gram880_left.bind (run row27686Orientation.signs 3 0x9541543143a7)) = box27686_8_gram881_run0 := by decide +kernel

private theorem box27686_8_gram881_run : box27686_8_gram880_left.bind (run row27686Orientation.signs 3 0x9541543143a7) = box27686_8_gram881_run0 :=
  box27686_8_gram881_run0_eq

private def box27686_8_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram881_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram881_left : Option (Grid 12) := box27686_8_gram881_leftRows.map Grid.ofRows
private theorem box27686_8_gram881_left_eq : splitChild? row27686Orientation.signs box27686_8_gram881_run0 0 0 1 10 (182007169120735) false = box27686_8_gram881_left := by decide +kernel

private def box27686_8_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram881_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram881_right : Option (Grid 12) := box27686_8_gram881_rightRows.map Grid.ofRows
private theorem box27686_8_gram881_right_eq : splitChild? row27686Orientation.signs box27686_8_gram881_run0 0 0 1 10 (182007169120735) true = box27686_8_gram881_right := by decide +kernel

private theorem box27686_8_gram882_run : box27686_8_gram881_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram881_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram881_left

private def box27686_8_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram881_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram882_left : Option (Grid 12) := box27686_8_gram882_leftRows.map Grid.ofRows
private theorem box27686_8_gram882_left_eq : splitChild? row27686Orientation.signs box27686_8_gram881_left 0 0 1 7 (-88234466724836) false = box27686_8_gram882_left := by decide +kernel

private def box27686_8_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram881_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram882_right : Option (Grid 12) := box27686_8_gram882_rightRows.map Grid.ofRows
private theorem box27686_8_gram882_right_eq : splitChild? row27686Orientation.signs box27686_8_gram881_left 0 0 1 7 (-88234466724836) true = box27686_8_gram882_right := by decide +kernel

private def box27686_8_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram882_left.bind (run row27686Orientation.signs 3 0x71a575a17531))).map Grid.toRows)
private def box27686_8_gram883_run0 : Option (Grid 12) := box27686_8_gram883_run0Rows.map Grid.ofRows
private theorem box27686_8_gram883_run0_eq : (box27686_8_gram882_left.bind (run row27686Orientation.signs 3 0x71a575a17531)) = box27686_8_gram883_run0 := by decide +kernel

private theorem box27686_8_gram883_run : box27686_8_gram882_left.bind (run row27686Orientation.signs 3 0x71a575a17531) = box27686_8_gram883_run0 :=
  box27686_8_gram883_run0_eq

def box27686_8_gram883 : Tree 12 := .close 3 0x71a575a17531
private theorem box27686_8_gram883_checked : box27686_8_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram883_run (by decide +kernel)

private def box27686_8_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram882_right.bind (run row27686Orientation.signs 8 0x9540403143a75073547175a1a4717031))).map Grid.toRows)
private def box27686_8_gram884_run0 : Option (Grid 12) := box27686_8_gram884_run0Rows.map Grid.ofRows
private theorem box27686_8_gram884_run0_eq : (box27686_8_gram882_right.bind (run row27686Orientation.signs 8 0x9540403143a75073547175a1a4717031)) = box27686_8_gram884_run0 := by decide +kernel

private theorem box27686_8_gram884_run : box27686_8_gram882_right.bind (run row27686Orientation.signs 8 0x9540403143a75073547175a1a4717031) = box27686_8_gram884_run0 :=
  box27686_8_gram884_run0_eq

private def box27686_8_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram884_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram884_left : Option (Grid 12) := box27686_8_gram884_leftRows.map Grid.ofRows
private theorem box27686_8_gram884_left_eq : splitChild? row27686Orientation.signs box27686_8_gram884_run0 0 0 3 7 (72908962913483) false = box27686_8_gram884_left := by decide +kernel

private def box27686_8_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram884_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram884_right : Option (Grid 12) := box27686_8_gram884_rightRows.map Grid.ofRows
private theorem box27686_8_gram884_right_eq : splitChild? row27686Orientation.signs box27686_8_gram884_run0 0 0 3 7 (72908962913483) true = box27686_8_gram884_right := by decide +kernel

private def box27686_8_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram884_left.bind (run row27686Orientation.signs 2 0x9753a051))).map Grid.toRows)
private def box27686_8_gram885_run0 : Option (Grid 12) := box27686_8_gram885_run0Rows.map Grid.ofRows
private theorem box27686_8_gram885_run0_eq : (box27686_8_gram884_left.bind (run row27686Orientation.signs 2 0x9753a051)) = box27686_8_gram885_run0 := by decide +kernel

private theorem box27686_8_gram885_run : box27686_8_gram884_left.bind (run row27686Orientation.signs 2 0x9753a051) = box27686_8_gram885_run0 :=
  box27686_8_gram885_run0_eq

private def box27686_8_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram885_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram885_left : Option (Grid 12) := box27686_8_gram885_leftRows.map Grid.ofRows
private theorem box27686_8_gram885_left_eq : splitChild? row27686Orientation.signs box27686_8_gram885_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram885_left := by decide +kernel

private def box27686_8_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram885_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram885_right : Option (Grid 12) := box27686_8_gram885_rightRows.map Grid.ofRows
private theorem box27686_8_gram885_right_eq : splitChild? row27686Orientation.signs box27686_8_gram885_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram885_right := by decide +kernel

private def box27686_8_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram885_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a075a3a273527363725371a34132a0984084a743a732a787a375a3a27380735371a451a341543150314031327043a732a787a375a3a471a3715371437175317031))).map Grid.toRows)
private def box27686_8_gram886_run0 : Option (Grid 12) := box27686_8_gram886_run0Rows.map Grid.ofRows
private theorem box27686_8_gram886_run0_eq : (box27686_8_gram885_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a075a3a273527363725371a34132a0984084a743a732a787a375a3a27380735371a451a341543150314031327043a732a787a375a3a471a3715371437175317031)) = box27686_8_gram886_run0 := by decide +kernel

private def box27686_8_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram886_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a0))).map Grid.toRows)
private def box27686_8_gram886_run32 : Option (Grid 12) := box27686_8_gram886_run32Rows.map Grid.ofRows
private theorem box27686_8_gram886_run32_eq : (box27686_8_gram886_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a0)) = box27686_8_gram886_run32 := by decide +kernel

private def box27686_8_gram886_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram886_run32.bind (run row27686Orientation.signs 20 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a675))).map Grid.toRows)
private def box27686_8_gram886_run64 : Option (Grid 12) := box27686_8_gram886_run64Rows.map Grid.ofRows
private theorem box27686_8_gram886_run64_eq : (box27686_8_gram886_run32.bind (run row27686Orientation.signs 20 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a675)) = box27686_8_gram886_run64 := by decide +kernel

private theorem box27686_8_gram886_run : box27686_8_gram885_left.bind (run row27686Orientation.signs 84 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a075a3a273527363725371a34132a0984084a743a732a787a375a3a27380735371a451a341543150314031327043a732a787a375a3a471a3715371437175317031) = box27686_8_gram886_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a075a3a273527363725371a34132a0984084a743a732a787a375a3a27380735371a451a341543150314031327043a732a787a375a3a471a3715371437175317031 box27686_8_gram886_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a0 box27686_8_gram886_run32_eq (box27686_8_gram886_run64_eq))

def box27686_8_gram886 : Tree 12 := .close 84 0x8621213086b996b832a798b69675617582739671a3518621762132a097409540213032a761a5a67587a375a3819398739573a273827391435371a35170515031a62132a097409140213032a761a5a67587a375a3a273a6537653904363525371a3517051403132a075a3a273527363725371a34132a0984084a743a732a787a375a3a27380735371a451a341543150314031327043a732a787a375a3a471a3715371437175317031
private theorem box27686_8_gram886_checked : box27686_8_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram886_run (by decide +kernel)

private def box27686_8_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram885_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b998b6617575a3827396715371862176212130321021a761a5a273827376a282a1a6212130321061a5a621984097409140213021a761a5a2734031327084a732a7a67587a38073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram887_run0 : Option (Grid 12) := box27686_8_gram887_run0Rows.map Grid.ofRows
private theorem box27686_8_gram887_run0_eq : (box27686_8_gram885_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b998b6617575a3827396715371862176212130321021a761a5a273827376a282a1a6212130321061a5a621984097409140213021a761a5a2734031327084a732a7a67587a38073914387a175a1a471a37143717031)) = box27686_8_gram887_run0 := by decide +kernel

private def box27686_8_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram887_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b998b6617575a38273967153718621762121303210))).map Grid.toRows)
private def box27686_8_gram887_run32 : Option (Grid 12) := box27686_8_gram887_run32Rows.map Grid.ofRows
private theorem box27686_8_gram887_run32_eq : (box27686_8_gram887_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b998b6617575a38273967153718621762121303210)) = box27686_8_gram887_run32 := by decide +kernel

private theorem box27686_8_gram887_run : box27686_8_gram885_right.bind (run row27686Orientation.signs 48 0x96b898b696718621762186b998b6617575a3827396715371862176212130321021a761a5a273827376a282a1a6212130321061a5a621984097409140213021a761a5a2734031327084a732a7a67587a38073914387a175a1a471a37143717031) = box27686_8_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b696718621762186b998b6617575a3827396715371862176212130321021a761a5a273827376a282a1a6212130321061a5a621984097409140213021a761a5a2734031327084a732a7a67587a38073914387a175a1a471a37143717031 box27686_8_gram887_run0_eq (box27686_8_gram887_run32_eq)

def box27686_8_gram887 : Tree 12 := .close 48 0x96b898b696718621762186b998b6617575a3827396715371862176212130321021a761a5a273827376a282a1a6212130321061a5a621984097409140213021a761a5a2734031327084a732a7a67587a38073914387a175a1a471a37143717031
private theorem box27686_8_gram887_checked : box27686_8_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram885_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram887_run (by decide +kernel)

def box27686_8_gram885 : Tree 12 := .split 2 0x9753a051 1 7 (-76512878925349) box27686_8_gram886 box27686_8_gram887
private theorem box27686_8_gram885_checked : box27686_8_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram884_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram885_run box27686_8_gram885_left_eq box27686_8_gram885_right_eq box27686_8_gram886_checked box27686_8_gram887_checked

private def box27686_8_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram884_right.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351a62132a0213032a761a5a67575a3a2735371a35132a075a3a27391435371403132a043a742a732a775a3a273a451a351a051543143a732a78073975353717031))).map Grid.toRows)
private def box27686_8_gram888_run0 : Option (Grid 12) := box27686_8_gram888_run0Rows.map Grid.ofRows
private theorem box27686_8_gram888_run0_eq : (box27686_8_gram884_right.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351a62132a0213032a761a5a67575a3a2735371a35132a075a3a27391435371403132a043a742a732a775a3a273a451a351a051543143a732a78073975353717031)) = box27686_8_gram888_run0 := by decide +kernel

private def box27686_8_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_run0.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351))).map Grid.toRows)
private def box27686_8_gram888_run32 : Option (Grid 12) := box27686_8_gram888_run32Rows.map Grid.ofRows
private theorem box27686_8_gram888_run32_eq : (box27686_8_gram888_run0.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351)) = box27686_8_gram888_run32 := by decide +kernel

private def box27686_8_gram888_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_run32.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a3517051))).map Grid.toRows)
private def box27686_8_gram888_run64 : Option (Grid 12) := box27686_8_gram888_run64Rows.map Grid.ofRows
private theorem box27686_8_gram888_run64_eq : (box27686_8_gram888_run32.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a3517051)) = box27686_8_gram888_run64 := by decide +kernel

private def box27686_8_gram888_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_run64.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a2738273807370329671))).map Grid.toRows)
private def box27686_8_gram888_run96 : Option (Grid 12) := box27686_8_gram888_run96Rows.map Grid.ofRows
private theorem box27686_8_gram888_run96_eq : (box27686_8_gram888_run64.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a2738273807370329671)) = box27686_8_gram888_run96 := by decide +kernel

private def box27686_8_gram888_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_run96.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_8_gram888_run128 : Option (Grid 12) := box27686_8_gram888_run128Rows.map Grid.ofRows
private theorem box27686_8_gram888_run128_eq : (box27686_8_gram888_run96.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_8_gram888_run128 := by decide +kernel

private theorem box27686_8_gram888_run : box27686_8_gram884_right.bind (run row27686Orientation.signs 129 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351a62132a0213032a761a5a67575a3a2735371a35132a075a3a27391435371403132a043a742a732a775a3a273a451a351a051543143a732a78073975353717031) = box27686_8_gram888_run128 :=
  run_from_eq row27686Orientation.signs 32 97 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351a62132a0213032a761a5a67575a3a2735371a35132a075a3a27391435371403132a043a742a732a775a3a273a451a351a051543143a732a78073975353717031 box27686_8_gram888_run0_eq (run_from_eq row27686Orientation.signs 32 65 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351 box27686_8_gram888_run32_eq (run_from_eq row27686Orientation.signs 32 33 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a3517051 box27686_8_gram888_run64_eq (run_from_eq row27686Orientation.signs 32 1 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a2738273807370329671 box27686_8_gram888_run96_eq (box27686_8_gram888_run128_eq))))

private def box27686_8_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram888_run128 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram888_left : Option (Grid 12) := box27686_8_gram888_leftRows.map Grid.ofRows
private theorem box27686_8_gram888_left_eq : splitChild? row27686Orientation.signs box27686_8_gram888_run128 0 0 1 7 (-76512878925349) false = box27686_8_gram888_left := by decide +kernel

private def box27686_8_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram888_run128 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram888_right : Option (Grid 12) := box27686_8_gram888_rightRows.map Grid.ofRows
private theorem box27686_8_gram888_right_eq : splitChild? row27686Orientation.signs box27686_8_gram888_run128 0 0 1 7 (-76512878925349) true = box27686_8_gram888_right := by decide +kernel

private def box27686_8_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_8_gram889_run0 : Option (Grid 12) := box27686_8_gram889_run0Rows.map Grid.ofRows
private theorem box27686_8_gram889_run0_eq : (box27686_8_gram888_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_8_gram889_run0 := by decide +kernel

private theorem box27686_8_gram889_run : box27686_8_gram888_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_8_gram889_run0 :=
  box27686_8_gram889_run0_eq

def box27686_8_gram889 : Tree 12 := .close 2 0xa1757531
private theorem box27686_8_gram889_checked : box27686_8_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram889_run (by decide +kernel)

private def box27686_8_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram888_right.bind (run row27686Orientation.signs 32 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a798b69576917661a5637575a3a2738273a073807395439143a472a072a6719671a471a3715371437142718761a6517051423170318621762132a0984097402130))).map Grid.toRows)
private def box27686_8_gram890_run0 : Option (Grid 12) := box27686_8_gram890_run0Rows.map Grid.ofRows
private theorem box27686_8_gram890_run0_eq : (box27686_8_gram888_right.bind (run row27686Orientation.signs 32 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a798b69576917661a5637575a3a2738273a073807395439143a472a072a6719671a471a3715371437142718761a6517051423170318621762132a0984097402130)) = box27686_8_gram890_run0 := by decide +kernel

private def box27686_8_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram890_run0.bind (run row27686Orientation.signs 32 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a7))).map Grid.toRows)
private def box27686_8_gram890_run32 : Option (Grid 12) := box27686_8_gram890_run32Rows.map Grid.ofRows
private theorem box27686_8_gram890_run32_eq : (box27686_8_gram890_run0.bind (run row27686Orientation.signs 32 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a7)) = box27686_8_gram890_run32 := by decide +kernel

private theorem box27686_8_gram890_run : box27686_8_gram888_right.bind (run row27686Orientation.signs 64 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a798b69576917661a5637575a3a2738273a073807395439143a472a072a6719671a471a3715371437142718761a6517051423170318621762132a0984097402130) = box27686_8_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a798b69576917661a5637575a3a2738273a073807395439143a472a072a6719671a471a3715371437142718761a6517051423170318621762132a0984097402130 box27686_8_gram890_run0_eq (box27686_8_gram890_run32_eq)

def box27686_8_gram890 : Tree 12 := .close 64 0x819798b6917661a59174975497a387a3a193a983a6738673a37281329671547187618261a651a3519741543176216321a94098402130321086b984a732a721a798b69576917661a5637575a3a2738273a073807395439143a472a072a6719671a471a3715371437142718761a6517051423170318621762132a0984097402130
private theorem box27686_8_gram890_checked : box27686_8_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram890_run (by decide +kernel)

def box27686_8_gram888 : Tree 12 := .split 129 0x86b984a732a798b6917661a587a375a3a2738273807370329671a651a351a6218621762132a098409740213086b984a732a798b6917661a5a27382738073703296715371a651a351a621862132a7917661a587a375a3a273827396715371a651a351a621762132a098409740213084a732a761a587a375a3a2735371a651a35170515031a62132a0213032a761a575a3a2735371a651a351a62132a0213032a761a575a3a273537175a35371a351a62132a02130632032a761a575a3a2735371a351a62132a0213032a761a5a67575a3a2735371a35132a075a3a27391435371403132a043a742a732a775a3a273a451a351a051543143a732a78073975353717031 1 7 (-76512878925349) box27686_8_gram889 box27686_8_gram890
private theorem box27686_8_gram888_checked : box27686_8_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram884_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram888_run box27686_8_gram888_left_eq box27686_8_gram888_right_eq box27686_8_gram889_checked box27686_8_gram890_checked

def box27686_8_gram884 : Tree 12 := .split 8 0x9540403143a75073547175a1a4717031 3 7 (72908962913483) box27686_8_gram885 box27686_8_gram888
private theorem box27686_8_gram884_checked : box27686_8_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram882_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram884_run box27686_8_gram884_left_eq box27686_8_gram884_right_eq box27686_8_gram885_checked box27686_8_gram888_checked

def box27686_8_gram882 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram883 box27686_8_gram884
private theorem box27686_8_gram882_checked : box27686_8_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram882_run box27686_8_gram882_left_eq box27686_8_gram882_right_eq box27686_8_gram883_checked box27686_8_gram884_checked

private def box27686_8_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram881_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram891_run0 : Option (Grid 12) := box27686_8_gram891_run0Rows.map Grid.ofRows
private theorem box27686_8_gram891_run0_eq : (box27686_8_gram881_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram891_run0 := by decide +kernel

private theorem box27686_8_gram891_run : box27686_8_gram881_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram891_run0 :=
  box27686_8_gram891_run0_eq

def box27686_8_gram891 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram891_checked : box27686_8_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram891_run (by decide +kernel)

def box27686_8_gram881 : Tree 12 := .split 3 0x9541543143a7 1 10 (182007169120735) box27686_8_gram882 box27686_8_gram891
private theorem box27686_8_gram881_checked : box27686_8_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram880_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram881_run box27686_8_gram881_left_eq box27686_8_gram881_right_eq box27686_8_gram882_checked box27686_8_gram891_checked

private def box27686_8_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram880_right.bind (run row27686Orientation.signs 5 0xa17575a3753171a57531))).map Grid.toRows)
private def box27686_8_gram892_run0 : Option (Grid 12) := box27686_8_gram892_run0Rows.map Grid.ofRows
private theorem box27686_8_gram892_run0_eq : (box27686_8_gram880_right.bind (run row27686Orientation.signs 5 0xa17575a3753171a57531)) = box27686_8_gram892_run0 := by decide +kernel

private theorem box27686_8_gram892_run : box27686_8_gram880_right.bind (run row27686Orientation.signs 5 0xa17575a3753171a57531) = box27686_8_gram892_run0 :=
  box27686_8_gram892_run0_eq

def box27686_8_gram892 : Tree 12 := .close 5 0xa17575a3753171a57531
private theorem box27686_8_gram892_checked : box27686_8_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram892_run (by decide +kernel)

def box27686_8_gram880 : Tree 12 := .split 4 0x75a154a1a451a351 3 7 (84958179441322) box27686_8_gram881 box27686_8_gram892
theorem box27686_8_gram880_checked : box27686_8_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram880_run box27686_8_gram880_left_eq box27686_8_gram880_right_eq box27686_8_gram881_checked box27686_8_gram892_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

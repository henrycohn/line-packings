module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

/-! # Gram checks for row 11986 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram23_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310))).map Grid.toRows)
private def box11986_11_gram33_run0 : Option (Grid 12) := box11986_11_gram33_run0Rows.map Grid.ofRows
private theorem box11986_11_gram33_run0_eq : (box11986_11_gram23_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310)) = box11986_11_gram33_run0 := by decide +kernel

private theorem box11986_11_gram33_run : box11986_11_gram23_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310) = box11986_11_gram33_run0 :=
  box11986_11_gram33_run0_eq

private def box11986_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram33_run0 0 0 0 5 (136948164337796) false).map Grid.toRows)
private def box11986_11_gram33_left : Option (Grid 12) := box11986_11_gram33_leftRows.map Grid.ofRows
private theorem box11986_11_gram33_left_eq : splitChild? row11986Orientation.signs box11986_11_gram33_run0 0 0 0 5 (136948164337796) false = box11986_11_gram33_left := by decide +kernel

private def box11986_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram33_run0 0 0 0 5 (136948164337796) true).map Grid.toRows)
private def box11986_11_gram33_right : Option (Grid 12) := box11986_11_gram33_rightRows.map Grid.ofRows
private theorem box11986_11_gram33_right_eq : splitChild? row11986Orientation.signs box11986_11_gram33_run0 0 0 0 5 (136948164337796) true = box11986_11_gram33_right := by decide +kernel

private theorem box11986_11_gram34_run : box11986_11_gram33_left.bind (run row11986Orientation.signs 0 0x0) = box11986_11_gram33_left :=
  run_from_zero row11986Orientation.signs 0 box11986_11_gram33_left

private def box11986_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram33_left 0 0 0 10 (117984754206374) false).map Grid.toRows)
private def box11986_11_gram34_left : Option (Grid 12) := box11986_11_gram34_leftRows.map Grid.ofRows
private theorem box11986_11_gram34_left_eq : splitChild? row11986Orientation.signs box11986_11_gram33_left 0 0 0 10 (117984754206374) false = box11986_11_gram34_left := by decide +kernel

private def box11986_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram33_left 0 0 0 10 (117984754206374) true).map Grid.toRows)
private def box11986_11_gram34_right : Option (Grid 12) := box11986_11_gram34_rightRows.map Grid.ofRows
private theorem box11986_11_gram34_right_eq : splitChild? row11986Orientation.signs box11986_11_gram33_left 0 0 0 10 (117984754206374) true = box11986_11_gram34_right := by decide +kernel

private def box11986_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram34_left.bind (run row11986Orientation.signs 15 0xa980907191a4a9809071904182a5a87591a451a4a75340a1a250a130a310))).map Grid.toRows)
private def box11986_11_gram35_run0 : Option (Grid 12) := box11986_11_gram35_run0Rows.map Grid.ofRows
private theorem box11986_11_gram35_run0_eq : (box11986_11_gram34_left.bind (run row11986Orientation.signs 15 0xa980907191a4a9809071904182a5a87591a451a4a75340a1a250a130a310)) = box11986_11_gram35_run0 := by decide +kernel

private theorem box11986_11_gram35_run : box11986_11_gram34_left.bind (run row11986Orientation.signs 15 0xa980907191a4a9809071904182a5a87591a451a4a75340a1a250a130a310) = box11986_11_gram35_run0 :=
  box11986_11_gram35_run0_eq

private def box11986_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram35_run0 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box11986_11_gram35_left : Option (Grid 12) := box11986_11_gram35_leftRows.map Grid.ofRows
private theorem box11986_11_gram35_left_eq : splitChild? row11986Orientation.signs box11986_11_gram35_run0 0 0 0 5 (120092705581941) false = box11986_11_gram35_left := by decide +kernel

private def box11986_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram35_run0 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box11986_11_gram35_right : Option (Grid 12) := box11986_11_gram35_rightRows.map Grid.ofRows
private theorem box11986_11_gram35_right_eq : splitChild? row11986Orientation.signs box11986_11_gram35_run0 0 0 0 5 (120092705581941) true = box11986_11_gram35_right := by decide +kernel

private def box11986_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram35_left.bind (run row11986Orientation.signs 32 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b27081702170b0a87285825380537053907292719071405184a054a0325070a57285a87591a480a37183a753825381539172405154a032a051a0a350a250a15021505130))).map Grid.toRows)
private def box11986_11_gram36_run0 : Option (Grid 12) := box11986_11_gram36_run0Rows.map Grid.ofRows
private theorem box11986_11_gram36_run0_eq : (box11986_11_gram35_left.bind (run row11986Orientation.signs 32 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b27081702170b0a87285825380537053907292719071405184a054a0325070a57285a87591a480a37183a753825381539172405154a032a051a0a350a250a15021505130)) = box11986_11_gram36_run0 := by decide +kernel

private def box11986_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram36_run0.bind (run row11986Orientation.signs 23 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b2708170))).map Grid.toRows)
private def box11986_11_gram36_run32 : Option (Grid 12) := box11986_11_gram36_run32Rows.map Grid.ofRows
private theorem box11986_11_gram36_run32_eq : (box11986_11_gram36_run0.bind (run row11986Orientation.signs 23 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b2708170)) = box11986_11_gram36_run32 := by decide +kernel

private theorem box11986_11_gram36_run : box11986_11_gram35_left.bind (run row11986Orientation.signs 55 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b27081702170b0a87285825380537053907292719071405184a054a0325070a57285a87591a480a37183a753825381539172405154a032a051a0a350a250a15021505130) = box11986_11_gram36_run32 :=
  run_from_eq row11986Orientation.signs 32 23 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b27081702170b0a87285825380537053907292719071405184a054a0325070a57285a87591a480a37183a753825381539172405154a032a051a0a350a250a15021505130 box11986_11_gram36_run0_eq (box11986_11_gram36_run32_eq)

def box11986_11_gram36 : Tree 12 := .close 55 0x8094905240717480954084ba74ba92b69084718390729271405184a054a08490b98097809580b480b870b27081702170b0a87285825380537053907292719071405184a054a0325070a57285a87591a480a37183a753825381539172405154a032a051a0a350a250a15021505130
private theorem box11986_11_gram36_checked : box11986_11_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram36_run (by decide +kernel)

private def box11986_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram35_right.bind (run row11986Orientation.signs 32 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729271b970b2969071b97091729072927190712170728571838153917281702170b0a882a580a570a57285a875a7538253705332a051a0a350a2505130))).map Grid.toRows)
private def box11986_11_gram37_run0 : Option (Grid 12) := box11986_11_gram37_run0Rows.map Grid.ofRows
private theorem box11986_11_gram37_run0_eq : (box11986_11_gram35_right.bind (run row11986Orientation.signs 32 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729271b970b2969071b97091729072927190712170728571838153917281702170b0a882a580a570a57285a875a7538253705332a051a0a350a2505130)) = box11986_11_gram37_run0 := by decide +kernel

private def box11986_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram37_run0.bind (run row11986Orientation.signs 25 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970))).map Grid.toRows)
private def box11986_11_gram37_run32 : Option (Grid 12) := box11986_11_gram37_run32Rows.map Grid.ofRows
private theorem box11986_11_gram37_run32_eq : (box11986_11_gram37_run0.bind (run row11986Orientation.signs 25 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970)) = box11986_11_gram37_run32 := by decide +kernel

private theorem box11986_11_gram37_run : box11986_11_gram35_right.bind (run row11986Orientation.signs 57 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729271b970b2969071b97091729072927190712170728571838153917281702170b0a882a580a570a57285a875a7538253705332a051a0a350a2505130) = box11986_11_gram37_run32 :=
  run_from_eq row11986Orientation.signs 32 25 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729271b970b2969071b97091729072927190712170728571838153917281702170b0a882a580a570a57285a875a7538253705332a051a0a350a2505130 box11986_11_gram37_run0_eq (box11986_11_gram37_run32_eq)

private def box11986_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram37_run32 0 0 0 10 (108961118224841) false).map Grid.toRows)
private def box11986_11_gram37_left : Option (Grid 12) := box11986_11_gram37_leftRows.map Grid.ofRows
private theorem box11986_11_gram37_left_eq : splitChild? row11986Orientation.signs box11986_11_gram37_run32 0 0 0 10 (108961118224841) false = box11986_11_gram37_left := by decide +kernel

private def box11986_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram37_run32 0 0 0 10 (108961118224841) true).map Grid.toRows)
private def box11986_11_gram37_right : Option (Grid 12) := box11986_11_gram37_rightRows.map Grid.ofRows
private theorem box11986_11_gram37_right_eq : splitChild? row11986Orientation.signs box11986_11_gram37_run32 0 0 0 10 (108961118224841) true = box11986_11_gram37_right := by decide +kernel

private def box11986_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram37_left.bind (run row11986Orientation.signs 15 0xb9629271b9809780b870b270b0a880a570a5a87591a4a7b2b072a250a130))).map Grid.toRows)
private def box11986_11_gram38_run0 : Option (Grid 12) := box11986_11_gram38_run0Rows.map Grid.ofRows
private theorem box11986_11_gram38_run0_eq : (box11986_11_gram37_left.bind (run row11986Orientation.signs 15 0xb9629271b9809780b870b270b0a880a570a5a87591a4a7b2b072a250a130)) = box11986_11_gram38_run0 := by decide +kernel

private theorem box11986_11_gram38_run : box11986_11_gram37_left.bind (run row11986Orientation.signs 15 0xb9629271b9809780b870b270b0a880a570a5a87591a4a7b2b072a250a130) = box11986_11_gram38_run0 :=
  box11986_11_gram38_run0_eq

def box11986_11_gram38 : Tree 12 := .close 15 0xb9629271b9809780b870b270b0a880a570a5a87591a4a7b2b072a250a130
private theorem box11986_11_gram38_checked : box11986_11_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram38_run (by decide +kernel)

private def box11986_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram37_right.bind (run row11986Orientation.signs 32 0xb9629271b9809780b870b2702170b0a8b8a792b6b29680a570a57285a875a7b29172b0729072b96292719071b970b2702170b29682a5728591a47183a7538153b072b96282a051a0b970b270a350a250a130))).map Grid.toRows)
private def box11986_11_gram39_run0 : Option (Grid 12) := box11986_11_gram39_run0Rows.map Grid.ofRows
private theorem box11986_11_gram39_run0_eq : (box11986_11_gram37_right.bind (run row11986Orientation.signs 32 0xb9629271b9809780b870b2702170b0a8b8a792b6b29680a570a57285a875a7b29172b0729072b96292719071b970b2702170b29682a5728591a47183a7538153b072b96282a051a0b970b270a350a250a130)) = box11986_11_gram39_run0 := by decide +kernel

private def box11986_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram39_run0.bind (run row11986Orientation.signs 9 0xb9629271b9809780b870b2702170b0a8b8a7))).map Grid.toRows)
private def box11986_11_gram39_run32 : Option (Grid 12) := box11986_11_gram39_run32Rows.map Grid.ofRows
private theorem box11986_11_gram39_run32_eq : (box11986_11_gram39_run0.bind (run row11986Orientation.signs 9 0xb9629271b9809780b870b2702170b0a8b8a7)) = box11986_11_gram39_run32 := by decide +kernel

private theorem box11986_11_gram39_run : box11986_11_gram37_right.bind (run row11986Orientation.signs 41 0xb9629271b9809780b870b2702170b0a8b8a792b6b29680a570a57285a875a7b29172b0729072b96292719071b970b2702170b29682a5728591a47183a7538153b072b96282a051a0b970b270a350a250a130) = box11986_11_gram39_run32 :=
  run_from_eq row11986Orientation.signs 32 9 0xb9629271b9809780b870b2702170b0a8b8a792b6b29680a570a57285a875a7b29172b0729072b96292719071b970b2702170b29682a5728591a47183a7538153b072b96282a051a0b970b270a350a250a130 box11986_11_gram39_run0_eq (box11986_11_gram39_run32_eq)

def box11986_11_gram39 : Tree 12 := .close 41 0xb9629271b9809780b870b2702170b0a8b8a792b6b29680a570a57285a875a7b29172b0729072b96292719071b970b2702170b29682a5728591a47183a7538153b072b96282a051a0b970b270a350a250a130
private theorem box11986_11_gram39_checked : box11986_11_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram39_run (by decide +kernel)

def box11986_11_gram37 : Tree 12 := .split 57 0xb296b072b962b970b270b296b072b962b970b270b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729271b970b2969071b97091729072927190712170728571838153917281702170b0a882a580a570a57285a875a7538253705332a051a0a350a2505130 0 10 (108961118224841) box11986_11_gram38 box11986_11_gram39
private theorem box11986_11_gram37_checked : box11986_11_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram37_run box11986_11_gram37_left_eq box11986_11_gram37_right_eq box11986_11_gram38_checked box11986_11_gram39_checked

def box11986_11_gram35 : Tree 12 := .split 15 0xa980907191a4a9809071904182a5a87591a451a4a75340a1a250a130a310 0 5 (120092705581941) box11986_11_gram36 box11986_11_gram37
private theorem box11986_11_gram35_checked : box11986_11_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram35_run box11986_11_gram35_left_eq box11986_11_gram35_right_eq box11986_11_gram36_checked box11986_11_gram37_checked

private def box11986_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram34_right.bind (run row11986Orientation.signs 3 0x91a440a1a130))).map Grid.toRows)
private def box11986_11_gram40_run0 : Option (Grid 12) := box11986_11_gram40_run0Rows.map Grid.ofRows
private theorem box11986_11_gram40_run0_eq : (box11986_11_gram34_right.bind (run row11986Orientation.signs 3 0x91a440a1a130)) = box11986_11_gram40_run0 := by decide +kernel

private theorem box11986_11_gram40_run : box11986_11_gram34_right.bind (run row11986Orientation.signs 3 0x91a440a1a130) = box11986_11_gram40_run0 :=
  box11986_11_gram40_run0_eq

private def box11986_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram40_run0 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box11986_11_gram40_left : Option (Grid 12) := box11986_11_gram40_leftRows.map Grid.ofRows
private theorem box11986_11_gram40_left_eq : splitChild? row11986Orientation.signs box11986_11_gram40_run0 0 0 0 5 (120092705581941) false = box11986_11_gram40_left := by decide +kernel

private def box11986_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram40_run0 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box11986_11_gram40_right : Option (Grid 12) := box11986_11_gram40_rightRows.map Grid.ofRows
private theorem box11986_11_gram40_right_eq : splitChild? row11986Orientation.signs box11986_11_gram40_run0 0 0 0 5 (120092705581941) true = box11986_11_gram40_right := by decide +kernel

private def box11986_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram40_left.bind (run row11986Orientation.signs 14 0x40a54351403154a0431040a5403154a0431040a554a040a554a051a0))).map Grid.toRows)
private def box11986_11_gram41_run0 : Option (Grid 12) := box11986_11_gram41_run0Rows.map Grid.ofRows
private theorem box11986_11_gram41_run0_eq : (box11986_11_gram40_left.bind (run row11986Orientation.signs 14 0x40a54351403154a0431040a5403154a0431040a554a040a554a051a0)) = box11986_11_gram41_run0 := by decide +kernel

private theorem box11986_11_gram41_run : box11986_11_gram40_left.bind (run row11986Orientation.signs 14 0x40a54351403154a0431040a5403154a0431040a554a040a554a051a0) = box11986_11_gram41_run0 :=
  box11986_11_gram41_run0_eq

private def box11986_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram41_run0 0 0 0 10 (127008390187907) false).map Grid.toRows)
private def box11986_11_gram41_left : Option (Grid 12) := box11986_11_gram41_leftRows.map Grid.ofRows
private theorem box11986_11_gram41_left_eq : splitChild? row11986Orientation.signs box11986_11_gram41_run0 0 0 0 10 (127008390187907) false = box11986_11_gram41_left := by decide +kernel

private def box11986_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram41_run0 0 0 0 10 (127008390187907) true).map Grid.toRows)
private def box11986_11_gram41_right : Option (Grid 12) := box11986_11_gram41_rightRows.map Grid.ofRows
private theorem box11986_11_gram41_right_eq : splitChild? row11986Orientation.signs box11986_11_gram41_run0 0 0 0 10 (127008390187907) true = box11986_11_gram41_right := by decide +kernel

private def box11986_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350))).map Grid.toRows)
private def box11986_11_gram42_run0 : Option (Grid 12) := box11986_11_gram42_run0Rows.map Grid.ofRows
private theorem box11986_11_gram42_run0_eq : (box11986_11_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350)) = box11986_11_gram42_run0 := by decide +kernel

private theorem box11986_11_gram42_run : box11986_11_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350) = box11986_11_gram42_run0 :=
  box11986_11_gram42_run0_eq

def box11986_11_gram42 : Tree 12 := .close 3 0x304143a0a350
private theorem box11986_11_gram42_checked : box11986_11_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram42_run (by decide +kernel)

private def box11986_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram41_right.bind (run row11986Orientation.signs 11 0x504154a051a0513040a551a4a154403154a051a0a130))).map Grid.toRows)
private def box11986_11_gram43_run0 : Option (Grid 12) := box11986_11_gram43_run0Rows.map Grid.ofRows
private theorem box11986_11_gram43_run0_eq : (box11986_11_gram41_right.bind (run row11986Orientation.signs 11 0x504154a051a0513040a551a4a154403154a051a0a130)) = box11986_11_gram43_run0 := by decide +kernel

private theorem box11986_11_gram43_run : box11986_11_gram41_right.bind (run row11986Orientation.signs 11 0x504154a051a0513040a551a4a154403154a051a0a130) = box11986_11_gram43_run0 :=
  box11986_11_gram43_run0_eq

def box11986_11_gram43 : Tree 12 := .close 11 0x504154a051a0513040a551a4a154403154a051a0a130
private theorem box11986_11_gram43_checked : box11986_11_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram43_run (by decide +kernel)

def box11986_11_gram41 : Tree 12 := .split 14 0x40a54351403154a0431040a5403154a0431040a554a040a554a051a0 0 10 (127008390187907) box11986_11_gram42 box11986_11_gram43
private theorem box11986_11_gram41_checked : box11986_11_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram41_run box11986_11_gram41_left_eq box11986_11_gram41_right_eq box11986_11_gram42_checked box11986_11_gram43_checked

private def box11986_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram40_right.bind (run row11986Orientation.signs 9 0x90718170705391729052927121a0a2505130))).map Grid.toRows)
private def box11986_11_gram44_run0 : Option (Grid 12) := box11986_11_gram44_run0Rows.map Grid.ofRows
private theorem box11986_11_gram44_run0_eq : (box11986_11_gram40_right.bind (run row11986Orientation.signs 9 0x90718170705391729052927121a0a2505130)) = box11986_11_gram44_run0 := by decide +kernel

private theorem box11986_11_gram44_run : box11986_11_gram40_right.bind (run row11986Orientation.signs 9 0x90718170705391729052927121a0a2505130) = box11986_11_gram44_run0 :=
  box11986_11_gram44_run0_eq

private def box11986_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram44_run0 0 0 0 10 (127008390187907) false).map Grid.toRows)
private def box11986_11_gram44_left : Option (Grid 12) := box11986_11_gram44_leftRows.map Grid.ofRows
private theorem box11986_11_gram44_left_eq : splitChild? row11986Orientation.signs box11986_11_gram44_run0 0 0 0 10 (127008390187907) false = box11986_11_gram44_left := by decide +kernel

private def box11986_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram44_run0 0 0 0 10 (127008390187907) true).map Grid.toRows)
private def box11986_11_gram44_right : Option (Grid 12) := box11986_11_gram44_rightRows.map Grid.ofRows
private theorem box11986_11_gram44_right_eq : splitChild? row11986Orientation.signs box11986_11_gram44_run0 0 0 0 10 (127008390187907) true = box11986_11_gram44_right := by decide +kernel

private def box11986_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram44_left.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a15474837183a75384538153907292719071435184a054a082a0a3104310b0a882a542a540a5a87591a451a47183a753815340a154a051a021a0a980a250a130a310))).map Grid.toRows)
private def box11986_11_gram45_run0 : Option (Grid 12) := box11986_11_gram45_run0Rows.map Grid.ofRows
private theorem box11986_11_gram45_run0_eq : (box11986_11_gram44_left.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a15474837183a75384538153907292719071435184a054a082a0a3104310b0a882a542a540a5a87591a451a47183a753815340a154a051a021a0a980a250a130a310)) = box11986_11_gram45_run0 := by decide +kernel

private def box11986_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_run0.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a154))).map Grid.toRows)
private def box11986_11_gram45_run32 : Option (Grid 12) := box11986_11_gram45_run32Rows.map Grid.ofRows
private theorem box11986_11_gram45_run32_eq : (box11986_11_gram45_run0.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a154)) = box11986_11_gram45_run32 := by decide +kernel

private def box11986_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_run32.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b4724071))).map Grid.toRows)
private def box11986_11_gram45_run64 : Option (Grid 12) := box11986_11_gram45_run64Rows.map Grid.ofRows
private theorem box11986_11_gram45_run64_eq : (box11986_11_gram45_run32.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b4724071)) = box11986_11_gram45_run64 := by decide +kernel

private def box11986_11_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_run64.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a7537453))).map Grid.toRows)
private def box11986_11_gram45_run96 : Option (Grid 12) := box11986_11_gram45_run96Rows.map Grid.ofRows
private theorem box11986_11_gram45_run96_eq : (box11986_11_gram45_run64.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a7537453)) = box11986_11_gram45_run96 := by decide +kernel

private def box11986_11_gram45_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_run96.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072))).map Grid.toRows)
private def box11986_11_gram45_run128 : Option (Grid 12) := box11986_11_gram45_run128Rows.map Grid.ofRows
private theorem box11986_11_gram45_run128_eq : (box11986_11_gram45_run96.bind (run row11986Orientation.signs 32 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072)) = box11986_11_gram45_run128 := by decide +kernel

private def box11986_11_gram45_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_run128.bind (run row11986Orientation.signs 27 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b296))).map Grid.toRows)
private def box11986_11_gram45_run160 : Option (Grid 12) := box11986_11_gram45_run160Rows.map Grid.ofRows
private theorem box11986_11_gram45_run160_eq : (box11986_11_gram45_run128.bind (run row11986Orientation.signs 27 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b296)) = box11986_11_gram45_run160 := by decide +kernel

private theorem box11986_11_gram45_run : box11986_11_gram44_left.bind (run row11986Orientation.signs 187 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a15474837183a75384538153907292719071435184a054a082a0a3104310b0a882a542a540a5a87591a451a47183a753815340a154a051a021a0a980a250a130a310) = box11986_11_gram45_run160 :=
  run_from_eq row11986Orientation.signs 32 155 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a15474837183a75384538153907292719071435184a054a082a0a3104310b0a882a542a540a5a87591a451a47183a753815340a154a051a021a0a980a250a130a310 box11986_11_gram45_run0_eq (run_from_eq row11986Orientation.signs 32 123 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a154 box11986_11_gram45_run32_eq (run_from_eq row11986Orientation.signs 32 91 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b4724071 box11986_11_gram45_run64_eq (run_from_eq row11986Orientation.signs 32 59 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a7537453 box11986_11_gram45_run96_eq (run_from_eq row11986Orientation.signs 32 27 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072 box11986_11_gram45_run128_eq (box11986_11_gram45_run160_eq)))))

private def box11986_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram45_run160 0 0 0 5 (128520434959868) false).map Grid.toRows)
private def box11986_11_gram45_left : Option (Grid 12) := box11986_11_gram45_leftRows.map Grid.ofRows
private theorem box11986_11_gram45_left_eq : splitChild? row11986Orientation.signs box11986_11_gram45_run160 0 0 0 5 (128520434959868) false = box11986_11_gram45_left := by decide +kernel

private def box11986_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram45_run160 0 0 0 5 (128520434959868) true).map Grid.toRows)
private def box11986_11_gram45_right : Option (Grid 12) := box11986_11_gram45_rightRows.map Grid.ofRows
private theorem box11986_11_gram45_right_eq : splitChild? row11986Orientation.signs box11986_11_gram45_run160 0 0 0 5 (128520434959868) true = box11986_11_gram45_right := by decide +kernel

private def box11986_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_left.bind (run row11986Orientation.signs 26 0x72baa2b7b2967285a753a7b2b962b271927182a021a0b970a310b29682a570a5b1a49174a15471838153b472b072b970a2505130))).map Grid.toRows)
private def box11986_11_gram46_run0 : Option (Grid 12) := box11986_11_gram46_run0Rows.map Grid.ofRows
private theorem box11986_11_gram46_run0_eq : (box11986_11_gram45_left.bind (run row11986Orientation.signs 26 0x72baa2b7b2967285a753a7b2b962b271927182a021a0b970a310b29682a570a5b1a49174a15471838153b472b072b970a2505130)) = box11986_11_gram46_run0 := by decide +kernel

private theorem box11986_11_gram46_run : box11986_11_gram45_left.bind (run row11986Orientation.signs 26 0x72baa2b7b2967285a753a7b2b962b271927182a021a0b970a310b29682a570a5b1a49174a15471838153b472b072b970a2505130) = box11986_11_gram46_run0 :=
  box11986_11_gram46_run0_eq

def box11986_11_gram46 : Tree 12 := .close 26 0x72baa2b7b2967285a753a7b2b962b271927182a021a0b970a310b29682a570a5b1a49174a15471838153b472b072b970a2505130
private theorem box11986_11_gram46_checked : box11986_11_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram46_run (by decide +kernel)

private def box11986_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram45_right.bind (run row11986Orientation.signs 23 0x42b742a74297b29674a5728554a3a75374538253a7b2b962b2719271435154a021a0b970a350a2503250a1505130))).map Grid.toRows)
private def box11986_11_gram47_run0 : Option (Grid 12) := box11986_11_gram47_run0Rows.map Grid.ofRows
private theorem box11986_11_gram47_run0_eq : (box11986_11_gram45_right.bind (run row11986Orientation.signs 23 0x42b742a74297b29674a5728554a3a75374538253a7b2b962b2719271435154a021a0b970a350a2503250a1505130)) = box11986_11_gram47_run0 := by decide +kernel

private theorem box11986_11_gram47_run : box11986_11_gram45_right.bind (run row11986Orientation.signs 23 0x42b742a74297b29674a5728554a3a75374538253a7b2b962b2719271435154a021a0b970a350a2503250a1505130) = box11986_11_gram47_run0 :=
  box11986_11_gram47_run0_eq

def box11986_11_gram47 : Tree 12 := .close 23 0x42b742a74297b29674a5728554a3a75374538253a7b2b962b2719271435154a021a0b970a350a2503250a1505130
private theorem box11986_11_gram47_checked : box11986_11_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram47_run (by decide +kernel)

def box11986_11_gram45 : Tree 12 := .split 187 0xb29640a572854375b1a491745174a154718374538153b4729172b0729072927190714071435154a082a042a021a0b97074ba4297b29640a5a875437591745174a1547183a75374538153b0729072927190714071435154a021a0b970a310b29640a57285437591745174a15471837453815391729072927190714071435154a082a021a0b97074bab0a840a5a875917451747183a75381539172b0729072927190714071a31074bab29672855174a1547183a753745381539172435154a082a021a0b970a31040a57285a8755174a154a7537453b072907292714071435154a082a0a31074bab29640a57285a875a154a753b472407154a082a042a021a0b970b470a31074bab0a8b29640a5a875a154a75374539072749192719071435154a0b480917292714071b970a31074ba21a0b4807285a15474837183a75384538153907292719071435184a054a082a0a3104310b0a882a542a540a5a87591a451a47183a753815340a154a051a021a0a980a250a130a310 0 5 (128520434959868) box11986_11_gram46 box11986_11_gram47
private theorem box11986_11_gram45_checked : box11986_11_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram45_run box11986_11_gram45_left_eq box11986_11_gram45_right_eq box11986_11_gram46_checked box11986_11_gram47_checked

private def box11986_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram44_right.bind (run row11986Orientation.signs 32 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a840a5a875a154a75384534351403184a054a082a04351403154a0a31040a5a154718381534351402154a042a0431082a540a591a451a440a154a021a0a250a130))).map Grid.toRows)
private def box11986_11_gram48_run0 : Option (Grid 12) := box11986_11_gram48_run0Rows.map Grid.ofRows
private theorem box11986_11_gram48_run0_eq : (box11986_11_gram44_right.bind (run row11986Orientation.signs 32 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a840a5a875a154a75384534351403184a054a082a04351403154a0a31040a5a154718381534351402154a042a0431082a540a591a451a440a154a021a0a250a130)) = box11986_11_gram48_run0 := by decide +kernel

private def box11986_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram48_run0.bind (run row11986Orientation.signs 32 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a8))).map Grid.toRows)
private def box11986_11_gram48_run32 : Option (Grid 12) := box11986_11_gram48_run32Rows.map Grid.ofRows
private theorem box11986_11_gram48_run32_eq : (box11986_11_gram48_run0.bind (run row11986Orientation.signs 32 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a8)) = box11986_11_gram48_run32 := by decide +kernel

private def box11986_11_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram48_run32.bind (run row11986Orientation.signs 26 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a0))).map Grid.toRows)
private def box11986_11_gram48_run64 : Option (Grid 12) := box11986_11_gram48_run64Rows.map Grid.ofRows
private theorem box11986_11_gram48_run64_eq : (box11986_11_gram48_run32.bind (run row11986Orientation.signs 26 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a0)) = box11986_11_gram48_run64 := by decide +kernel

private theorem box11986_11_gram48_run : box11986_11_gram44_right.bind (run row11986Orientation.signs 90 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a840a5a875a154a75384534351403184a054a082a04351403154a0a31040a5a154718381534351402154a042a0431082a540a591a451a440a154a021a0a250a130) = box11986_11_gram48_run64 :=
  run_from_eq row11986Orientation.signs 32 58 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a840a5a875a154a75384534351403184a054a082a04351403154a0a31040a5a154718381534351402154a042a0431082a540a591a451a440a154a021a0a250a130 box11986_11_gram48_run0_eq (run_from_eq row11986Orientation.signs 32 26 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a8 box11986_11_gram48_run32_eq (box11986_11_gram48_run64_eq))

private def box11986_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram48_run64 0 0 0 5 (128520434959868) false).map Grid.toRows)
private def box11986_11_gram48_left : Option (Grid 12) := box11986_11_gram48_leftRows.map Grid.ofRows
private theorem box11986_11_gram48_left_eq : splitChild? row11986Orientation.signs box11986_11_gram48_run64 0 0 0 5 (128520434959868) false = box11986_11_gram48_left := by decide +kernel

private def box11986_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram48_run64 0 0 0 5 (128520434959868) true).map Grid.toRows)
private def box11986_11_gram48_right : Option (Grid 12) := box11986_11_gram48_rightRows.map Grid.ofRows
private theorem box11986_11_gram48_right_eq : splitChild? row11986Orientation.signs box11986_11_gram48_run64 0 0 0 5 (128520434959868) true = box11986_11_gram48_right := by decide +kernel

private def box11986_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram48_left.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a042a051a021a0b970a310431074bab0a8b29682a542a570a540a57285a875a154a7537453b4729072927190714071435154a082a042a021a0b970a2505130a310))).map Grid.toRows)
private def box11986_11_gram49_run0 : Option (Grid 12) := box11986_11_gram49_run0Rows.map Grid.ofRows
private theorem box11986_11_gram49_run0_eq : (box11986_11_gram48_left.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a042a051a021a0b970a310431074bab0a8b29682a542a570a540a57285a875a154a7537453b4729072927190714071435154a082a042a021a0b970a2505130a310)) = box11986_11_gram49_run0 := by decide +kernel

private def box11986_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram49_run0.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a0))).map Grid.toRows)
private def box11986_11_gram49_run32 : Option (Grid 12) := box11986_11_gram49_run32Rows.map Grid.ofRows
private theorem box11986_11_gram49_run32_eq : (box11986_11_gram49_run0.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a0)) = box11986_11_gram49_run32 := by decide +kernel

private def box11986_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram49_run32.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a7537453))).map Grid.toRows)
private def box11986_11_gram49_run64 : Option (Grid 12) := box11986_11_gram49_run64Rows.map Grid.ofRows
private theorem box11986_11_gram49_run64_eq : (box11986_11_gram49_run32.bind (run row11986Orientation.signs 32 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a7537453)) = box11986_11_gram49_run64 := by decide +kernel

private def box11986_11_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram49_run64.bind (run row11986Orientation.signs 8 0x542154a051a021a0a240513051204297))).map Grid.toRows)
private def box11986_11_gram49_run96 : Option (Grid 12) := box11986_11_gram49_run96Rows.map Grid.ofRows
private theorem box11986_11_gram49_run96_eq : (box11986_11_gram49_run64.bind (run row11986Orientation.signs 8 0x542154a051a021a0a240513051204297)) = box11986_11_gram49_run96 := by decide +kernel

private theorem box11986_11_gram49_run : box11986_11_gram48_left.bind (run row11986Orientation.signs 104 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a042a051a021a0b970a310431074bab0a8b29682a542a570a540a57285a875a154a7537453b4729072927190714071435154a082a042a021a0b970a2505130a310) = box11986_11_gram49_run96 :=
  run_from_eq row11986Orientation.signs 32 72 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a042a051a021a0b970a310431074bab0a8b29682a542a570a540a57285a875a154a7537453b4729072927190714071435154a082a042a021a0b970a2505130a310 box11986_11_gram49_run0_eq (run_from_eq row11986Orientation.signs 32 40 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a0 box11986_11_gram49_run32_eq (run_from_eq row11986Orientation.signs 32 8 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a7537453 box11986_11_gram49_run64_eq (box11986_11_gram49_run96_eq)))

def box11986_11_gram49 : Tree 12 := .close 104 0x542154a051a021a0a240513051204297219792b640a572859174a1547183745381539172b2719271407154a082a051a021a0b970431074bab0a840a57285a8754375b1a491745174a1547183a75374538153b47291729072b27192719071407154a082a042a051a021a0a310431074ba4297b29640a57285a875b1a45174a154a7537453b47291729271407154a082a042a051a021a0b970a310431074bab0a8b29682a542a570a540a57285a875a154a7537453b4729072927190714071435154a082a042a021a0b970a2505130a310
private theorem box11986_11_gram49_checked : box11986_11_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram49_run (by decide +kernel)

private def box11986_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram48_right.bind (run row11986Orientation.signs 22 0x9076907476b260b2b072b271407121a074ba7285b1a4a1547183a753825381537053b470a350a25032505130))).map Grid.toRows)
private def box11986_11_gram50_run0 : Option (Grid 12) := box11986_11_gram50_run0Rows.map Grid.ofRows
private theorem box11986_11_gram50_run0_eq : (box11986_11_gram48_right.bind (run row11986Orientation.signs 22 0x9076907476b260b2b072b271407121a074ba7285b1a4a1547183a753825381537053b470a350a25032505130)) = box11986_11_gram50_run0 := by decide +kernel

private theorem box11986_11_gram50_run : box11986_11_gram48_right.bind (run row11986Orientation.signs 22 0x9076907476b260b2b072b271407121a074ba7285b1a4a1547183a753825381537053b470a350a25032505130) = box11986_11_gram50_run0 :=
  box11986_11_gram50_run0_eq

def box11986_11_gram50 : Tree 12 := .close 22 0x9076907476b260b2b072b271407121a074ba7285b1a4a1547183a753825381537053b470a350a25032505130
private theorem box11986_11_gram50_checked : box11986_11_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram50_run (by decide +kernel)

def box11986_11_gram48 : Tree 12 := .split 90 0x74bab29640a5a875a154a753745391729072407154a0b480b9707410a31084ba74ba40a57285a875a154a7538453435154a082a021a0b4807480a31040a5a15484539072927190714071435154a074bab480407174ba8453435154a0b480407184a074bab0a87285a8757483a753b480a310b0a840a5a875a154a75384534351403184a054a082a04351403154a0a31040a5a154718381534351402154a042a0431082a540a591a451a440a154a021a0a250a130 0 5 (128520434959868) box11986_11_gram49 box11986_11_gram50
private theorem box11986_11_gram48_checked : box11986_11_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram48_run box11986_11_gram48_left_eq box11986_11_gram48_right_eq box11986_11_gram49_checked box11986_11_gram50_checked

def box11986_11_gram44 : Tree 12 := .split 9 0x90718170705391729052927121a0a2505130 0 10 (127008390187907) box11986_11_gram45 box11986_11_gram48
private theorem box11986_11_gram44_checked : box11986_11_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram44_run box11986_11_gram44_left_eq box11986_11_gram44_right_eq box11986_11_gram45_checked box11986_11_gram48_checked

def box11986_11_gram40 : Tree 12 := .split 3 0x91a440a1a130 0 5 (120092705581941) box11986_11_gram41 box11986_11_gram44
private theorem box11986_11_gram40_checked : box11986_11_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram40_run box11986_11_gram40_left_eq box11986_11_gram40_right_eq box11986_11_gram41_checked box11986_11_gram44_checked

def box11986_11_gram34 : Tree 12 := .split 0 0x0 0 10 (117984754206374) box11986_11_gram35 box11986_11_gram40
private theorem box11986_11_gram34_checked : box11986_11_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram34_run box11986_11_gram34_left_eq box11986_11_gram34_right_eq box11986_11_gram35_checked box11986_11_gram40_checked

private def box11986_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram33_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_11_gram51_run0 : Option (Grid 12) := box11986_11_gram51_run0Rows.map Grid.ofRows
private theorem box11986_11_gram51_run0_eq : (box11986_11_gram33_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_11_gram51_run0 := by decide +kernel

private theorem box11986_11_gram51_run : box11986_11_gram33_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_11_gram51_run0 :=
  box11986_11_gram51_run0_eq

def box11986_11_gram51 : Tree 12 := .close 1 0x5130
private theorem box11986_11_gram51_checked : box11986_11_gram51.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram51_run (by decide +kernel)

def box11986_11_gram33 : Tree 12 := .split 4 0xa375a780a130a310 0 5 (136948164337796) box11986_11_gram34 box11986_11_gram51
theorem box11986_11_gram33_checked : box11986_11_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram33_run box11986_11_gram33_left_eq box11986_11_gram33_right_eq box11986_11_gram34_checked box11986_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

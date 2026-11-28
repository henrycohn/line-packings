module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1047_right.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_16_gram1067_run0 : Option (Grid 12) := box27686_16_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1067_run0_eq : (box27686_16_gram1047_right.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_16_gram1067_run0 := by decide +kernel

private theorem box27686_16_gram1067_run : box27686_16_gram1047_right.bind (run row27686Orientation.signs 1 0x75a3) = box27686_16_gram1067_run0 :=
  box27686_16_gram1067_run0_eq

private def box27686_16_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1067_run0 0 0 1 10 (183840956603773) false).map Grid.toRows)
private def box27686_16_gram1067_left : Option (Grid 12) := box27686_16_gram1067_leftRows.map Grid.ofRows
private theorem box27686_16_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1067_run0 0 0 1 10 (183840956603773) false = box27686_16_gram1067_left := by decide +kernel

private def box27686_16_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1067_run0 0 0 1 10 (183840956603773) true).map Grid.toRows)
private def box27686_16_gram1067_right : Option (Grid 12) := box27686_16_gram1067_rightRows.map Grid.ofRows
private theorem box27686_16_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1067_run0 0 0 1 10 (183840956603773) true = box27686_16_gram1067_right := by decide +kernel

private theorem box27686_16_gram1068_run : box27686_16_gram1067_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1067_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1067_left

private def box27686_16_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1067_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram1068_left : Option (Grid 12) := box27686_16_gram1068_leftRows.map Grid.ofRows
private theorem box27686_16_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1067_left 0 0 1 7 (-91492429629099) false = box27686_16_gram1068_left := by decide +kernel

private def box27686_16_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1067_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram1068_right : Option (Grid 12) := box27686_16_gram1068_rightRows.map Grid.ofRows
private theorem box27686_16_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1067_left 0 0 1 7 (-91492429629099) true = box27686_16_gram1068_right := by decide +kernel

private def box27686_16_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1068_left.bind (run row27686Orientation.signs 17 0x4351547175a3a34153714351547175a3a34143a795745073a4715471973170319230))).map Grid.toRows)
private def box27686_16_gram1069_run0 : Option (Grid 12) := box27686_16_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1069_run0_eq : (box27686_16_gram1068_left.bind (run row27686Orientation.signs 17 0x4351547175a3a34153714351547175a3a34143a795745073a4715471973170319230)) = box27686_16_gram1069_run0 := by decide +kernel

private theorem box27686_16_gram1069_run : box27686_16_gram1068_left.bind (run row27686Orientation.signs 17 0x4351547175a3a34153714351547175a3a34143a795745073a4715471973170319230) = box27686_16_gram1069_run0 :=
  box27686_16_gram1069_run0_eq

private def box27686_16_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1069_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1069_left : Option (Grid 12) := box27686_16_gram1069_leftRows.map Grid.ofRows
private theorem box27686_16_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1069_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1069_left := by decide +kernel

private def box27686_16_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1069_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1069_right : Option (Grid 12) := box27686_16_gram1069_rightRows.map Grid.ofRows
private theorem box27686_16_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1069_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1069_right := by decide +kernel

private def box27686_16_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1069_left.bind (run row27686Orientation.signs 32 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273a451a341543143a7437554715371a451a341543132a0984043a7437575a38493a27354715371a34154314031984084a743a787a375a380a3a051a34170315031))).map Grid.toRows)
private def box27686_16_gram1070_run0 : Option (Grid 12) := box27686_16_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1070_run0_eq : (box27686_16_gram1069_left.bind (run row27686Orientation.signs 32 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273a451a341543143a7437554715371a451a341543132a0984043a7437575a38493a27354715371a34154314031984084a743a787a375a380a3a051a34170315031)) = box27686_16_gram1070_run0 := by decide +kernel

private def box27686_16_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1070_run0.bind (run row27686Orientation.signs 32 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273))).map Grid.toRows)
private def box27686_16_gram1070_run32 : Option (Grid 12) := box27686_16_gram1070_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1070_run32_eq : (box27686_16_gram1070_run0.bind (run row27686Orientation.signs 32 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273)) = box27686_16_gram1070_run32 := by decide +kernel

private def box27686_16_gram1070_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1070_run32.bind (run row27686Orientation.signs 5 0x43a7a2735371a451a341))).map Grid.toRows)
private def box27686_16_gram1070_run64 : Option (Grid 12) := box27686_16_gram1070_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1070_run64_eq : (box27686_16_gram1070_run32.bind (run row27686Orientation.signs 5 0x43a7a2735371a451a341)) = box27686_16_gram1070_run64 := by decide +kernel

private theorem box27686_16_gram1070_run : box27686_16_gram1069_left.bind (run row27686Orientation.signs 69 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273a451a341543143a7437554715371a451a341543132a0984043a7437575a38493a27354715371a34154314031984084a743a787a375a380a3a051a34170315031) = box27686_16_gram1070_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273a451a341543143a7437554715371a451a341543132a0984043a7437575a38493a27354715371a34154314031984084a743a787a375a380a3a051a34170315031 box27686_16_gram1070_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273 box27686_16_gram1070_run32_eq (box27686_16_gram1070_run64_eq))

private def box27686_16_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1070_run64 0 0 1 10 (172297390731938) false).map Grid.toRows)
private def box27686_16_gram1070_left : Option (Grid 12) := box27686_16_gram1070_leftRows.map Grid.ofRows
private theorem box27686_16_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1070_run64 0 0 1 10 (172297390731938) false = box27686_16_gram1070_left := by decide +kernel

private def box27686_16_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1070_run64 0 0 1 10 (172297390731938) true).map Grid.toRows)
private def box27686_16_gram1070_right : Option (Grid 12) := box27686_16_gram1070_rightRows.map Grid.ofRows
private theorem box27686_16_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1070_run64 0 0 1 10 (172297390731938) true = box27686_16_gram1070_right := by decide +kernel

private def box27686_16_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1070_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a34154315031403132a0a94043a761a5a67575a390a3a983a2735273a07363725371a451a3415431403132a0a94043a775a3a273a471a451a051a34154315031403132a0))).map Grid.toRows)
private def box27686_16_gram1071_run0 : Option (Grid 12) := box27686_16_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1071_run0_eq : (box27686_16_gram1070_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a34154315031403132a0a94043a761a5a67575a390a3a983a2735273a07363725371a451a3415431403132a0a94043a775a3a273a471a451a051a34154315031403132a0)) = box27686_16_gram1071_run0 := by decide +kernel

private def box27686_16_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1071_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a3415431))).map Grid.toRows)
private def box27686_16_gram1071_run32 : Option (Grid 12) := box27686_16_gram1071_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1071_run32_eq : (box27686_16_gram1071_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a3415431)) = box27686_16_gram1071_run32 := by decide +kernel

private def box27686_16_gram1071_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1071_run32.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_16_gram1071_run64 : Option (Grid 12) := box27686_16_gram1071_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1071_run64_eq : (box27686_16_gram1071_run32.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_16_gram1071_run64 := by decide +kernel

private theorem box27686_16_gram1071_run : box27686_16_gram1070_left.bind (run row27686Orientation.signs 66 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a34154315031403132a0a94043a761a5a67575a390a3a983a2735273a07363725371a451a3415431403132a0a94043a775a3a273a471a451a051a34154315031403132a0) = box27686_16_gram1071_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a34154315031403132a0a94043a761a5a67575a390a3a983a2735273a07363725371a451a3415431403132a0a94043a775a3a273a471a451a051a34154315031403132a0 box27686_16_gram1071_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a3415431 box27686_16_gram1071_run32_eq (box27686_16_gram1071_run64_eq))

def box27686_16_gram1071 : Tree 12 := .close 66 0x63b8b39898b696838621632186b996a561a598739573a62196a0a9409740954061a5a67587a375a390a370a3a27382732173a073a653635260525371a4516051a34154315031403132a0a94043a761a5a67575a390a3a983a2735273a07363725371a451a3415431403132a0a94043a775a3a273a471a451a051a34154315031403132a0
private theorem box27686_16_gram1071_checked : box27686_16_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1070_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1071_run (by decide +kernel)

private def box27686_16_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1070_right.bind (run row27686Orientation.signs 32 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a27382732173a6537153914370a263525371a451a3415431a031403132a0a9409740b3a843a787a375a352a370a3a27352736372a471a451a051a341a031403132a0))).map Grid.toRows)
private def box27686_16_gram1072_run0 : Option (Grid 12) := box27686_16_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1072_run0_eq : (box27686_16_gram1070_right.bind (run row27686Orientation.signs 32 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a27382732173a6537153914370a263525371a451a3415431a031403132a0a9409740b3a843a787a375a352a370a3a27352736372a471a451a051a341a031403132a0)) = box27686_16_gram1072_run0 := by decide +kernel

private def box27686_16_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1072_run0.bind (run row27686Orientation.signs 30 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a273))).map Grid.toRows)
private def box27686_16_gram1072_run32 : Option (Grid 12) := box27686_16_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1072_run32_eq : (box27686_16_gram1072_run0.bind (run row27686Orientation.signs 30 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a273)) = box27686_16_gram1072_run32 := by decide +kernel

private theorem box27686_16_gram1072_run : box27686_16_gram1070_right.bind (run row27686Orientation.signs 62 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a27382732173a6537153914370a263525371a451a3415431a031403132a0a9409740b3a843a787a375a352a370a3a27352736372a471a451a051a341a031403132a0) = box27686_16_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a27382732173a6537153914370a263525371a451a3415431a031403132a0a9409740b3a843a787a375a352a370a3a27352736372a471a451a051a341a031403132a0 box27686_16_gram1072_run0_eq (box27686_16_gram1072_run32_eq)

def box27686_16_gram1072 : Tree 12 := .close 62 0x52b6529696a592a3a973b5739573b781b281a62132a0a94097409540b7a8b1a8b39861a5a67587a375a381a390a370a350a3b193ba83a9739873a27382732173a6537153914370a263525371a451a3415431a031403132a0a9409740b3a843a787a375a352a370a3a27352736372a471a451a051a341a031403132a0
private theorem box27686_16_gram1072_checked : box27686_16_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1070_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1072_run (by decide +kernel)

def box27686_16_gram1070 : Tree 12 := .split 69 0x43a7a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a043a775a3a451a341543143a75371a451a341543143a7437575a3a273a451a341543143a7437554715371a451a341543132a0984043a7437575a38493a27354715371a34154314031984084a743a787a375a380a3a051a34170315031 1 10 (172297390731938) box27686_16_gram1071 box27686_16_gram1072
private theorem box27686_16_gram1070_checked : box27686_16_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1069_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1070_run box27686_16_gram1070_left_eq box27686_16_gram1070_right_eq box27686_16_gram1071_checked box27686_16_gram1072_checked

private def box27686_16_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1069_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531))).map Grid.toRows)
private def box27686_16_gram1073_run0 : Option (Grid 12) := box27686_16_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1073_run0_eq : (box27686_16_gram1069_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531)) = box27686_16_gram1073_run0 := by decide +kernel

private theorem box27686_16_gram1073_run : box27686_16_gram1069_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531) = box27686_16_gram1073_run0 :=
  box27686_16_gram1073_run0_eq

def box27686_16_gram1073 : Tree 12 := .close 7 0x753171a5a17575a35371a3417531
private theorem box27686_16_gram1073_checked : box27686_16_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1069_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1073_run (by decide +kernel)

def box27686_16_gram1069 : Tree 12 := .split 17 0x4351547175a3a34153714351547175a3a34143a795745073a4715471973170319230 3 7 (51741067376034) box27686_16_gram1070 box27686_16_gram1073
private theorem box27686_16_gram1069_checked : box27686_16_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1068_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1069_run box27686_16_gram1069_left_eq box27686_16_gram1069_right_eq box27686_16_gram1070_checked box27686_16_gram1073_checked

private def box27686_16_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1068_right.bind (run row27686Orientation.signs 4 0x95419230a4715471))).map Grid.toRows)
private def box27686_16_gram1074_run0 : Option (Grid 12) := box27686_16_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1074_run0_eq : (box27686_16_gram1068_right.bind (run row27686Orientation.signs 4 0x95419230a4715471)) = box27686_16_gram1074_run0 := by decide +kernel

private theorem box27686_16_gram1074_run : box27686_16_gram1068_right.bind (run row27686Orientation.signs 4 0x95419230a4715471) = box27686_16_gram1074_run0 :=
  box27686_16_gram1074_run0_eq

private def box27686_16_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1074_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1074_left : Option (Grid 12) := box27686_16_gram1074_leftRows.map Grid.ofRows
private theorem box27686_16_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1074_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1074_left := by decide +kernel

private def box27686_16_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1074_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1074_right : Option (Grid 12) := box27686_16_gram1074_rightRows.map Grid.ofRows
private theorem box27686_16_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1074_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1074_right := by decide +kernel

private def box27686_16_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1074_left.bind (run row27686Orientation.signs 3 0x403143a787a3))).map Grid.toRows)
private def box27686_16_gram1075_run0 : Option (Grid 12) := box27686_16_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1075_run0_eq : (box27686_16_gram1074_left.bind (run row27686Orientation.signs 3 0x403143a787a3)) = box27686_16_gram1075_run0 := by decide +kernel

private theorem box27686_16_gram1075_run : box27686_16_gram1074_left.bind (run row27686Orientation.signs 3 0x403143a787a3) = box27686_16_gram1075_run0 :=
  box27686_16_gram1075_run0_eq

private def box27686_16_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1075_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1075_left : Option (Grid 12) := box27686_16_gram1075_leftRows.map Grid.ofRows
private theorem box27686_16_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1075_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1075_left := by decide +kernel

private def box27686_16_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1075_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1075_right : Option (Grid 12) := box27686_16_gram1075_rightRows.map Grid.ofRows
private theorem box27686_16_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1075_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1075_right := by decide +kernel

private def box27686_16_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1075_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a65391436352537197a387a375a3527390435371a341403143a775a3217363725371a3413270a940984084a775a3a0738073507387a1a471637153714371a3417031))).map Grid.toRows)
private def box27686_16_gram1076_run0 : Option (Grid 12) := box27686_16_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1076_run0_eq : (box27686_16_gram1075_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a65391436352537197a387a375a3527390435371a341403143a775a3217363725371a3413270a940984084a775a3a0738073507387a1a471637153714371a3417031)) = box27686_16_gram1076_run0 := by decide +kernel

private def box27686_16_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1076_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a653))).map Grid.toRows)
private def box27686_16_gram1076_run32 : Option (Grid 12) := box27686_16_gram1076_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1076_run32_eq : (box27686_16_gram1076_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a653)) = box27686_16_gram1076_run32 := by decide +kernel

private def box27686_16_gram1076_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1076_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a675))).map Grid.toRows)
private def box27686_16_gram1076_run64 : Option (Grid 12) := box27686_16_gram1076_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1076_run64_eq : (box27686_16_gram1076_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a675)) = box27686_16_gram1076_run64 := by decide +kernel

private def box27686_16_gram1076_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1076_run64.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6637596718621762186b996b8))).map Grid.toRows)
private def box27686_16_gram1076_run96 : Option (Grid 12) := box27686_16_gram1076_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1076_run96_eq : (box27686_16_gram1076_run64.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6637596718621762186b996b8)) = box27686_16_gram1076_run96 := by decide +kernel

private theorem box27686_16_gram1076_run : box27686_16_gram1075_left.bind (run row27686Orientation.signs 106 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a65391436352537197a387a375a3527390435371a341403143a775a3217363725371a3413270a940984084a775a3a0738073507387a1a471637153714371a3417031) = box27686_16_gram1076_run96 :=
  run_from_eq row27686Orientation.signs 32 74 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a65391436352537197a387a375a3527390435371a341403143a775a3217363725371a3413270a940984084a775a3a0738073507387a1a471637153714371a3417031 box27686_16_gram1076_run0_eq (run_from_eq row27686Orientation.signs 32 42 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a653 box27686_16_gram1076_run32_eq (run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a675 box27686_16_gram1076_run64_eq (box27686_16_gram1076_run96_eq)))

def box27686_16_gram1076 : Tree 12 := .close 106 0x63b996b8b39898b6637596718621762186b996b89675617596718621762186b996b861a576929671a6218621974086b961a58193987395737692967195719031a62161a592a37692a621a9409740914061a5a67596a375a392a3a9736352967153719031a62161a5a67575a3a621a9409740914061a5914376a2a051903150314031a621914043a761a5a675a27382735273a65391436352537197a387a375a3527390435371a341403143a775a3217363725371a3413270a940984084a775a3a0738073507387a1a471637153714371a3417031
private theorem box27686_16_gram1076_checked : box27686_16_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1075_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1076_run (by decide +kernel)

private def box27686_16_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1075_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a65376926352537192a032a0a940984097a387a375a392a381a390a3a273527380739143637284715371a34140313270a94084a743a775a3a073a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram1077_run0 : Option (Grid 12) := box27686_16_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1077_run0_eq : (box27686_16_gram1075_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a65376926352537192a032a0a940984097a387a375a392a381a390a3a273527380739143637284715371a34140313270a94084a743a775a3a073a07287a1a471a371537143717031)) = box27686_16_gram1077_run0 := by decide +kernel

private def box27686_16_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1077_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a653769263525371))).map Grid.toRows)
private def box27686_16_gram1077_run32 : Option (Grid 12) := box27686_16_gram1077_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1077_run32_eq : (box27686_16_gram1077_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a653769263525371)) = box27686_16_gram1077_run32 := by decide +kernel

private def box27686_16_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1077_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696718621))).map Grid.toRows)
private def box27686_16_gram1077_run64 : Option (Grid 12) := box27686_16_gram1077_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1077_run64_eq : (box27686_16_gram1077_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696718621)) = box27686_16_gram1077_run64 := by decide +kernel

private theorem box27686_16_gram1077_run : box27686_16_gram1075_right.bind (run row27686Orientation.signs 69 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a65376926352537192a032a0a940984097a387a375a392a381a390a3a273527380739143637284715371a34140313270a94084a743a775a3a073a07287a1a471a371537143717031) = box27686_16_gram1077_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a65376926352537192a032a0a940984097a387a375a392a381a390a3a273527380739143637284715371a34140313270a94084a743a775a3a073a07287a1a471a371537143717031 box27686_16_gram1077_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a653769263525371 box27686_16_gram1077_run32_eq (box27686_16_gram1077_run64_eq))

def box27686_16_gram1077 : Tree 12 := .close 69 0x86b996b898b696718621762186b921a7967561759873a273827396719571762161a5217376929672a62132a09740914021a761a5a67597a375a392a390a3a2732173a65376926352537192a032a0a940984097a387a375a392a381a390a3a273527380739143637284715371a34140313270a94084a743a775a3a073a07287a1a471a371537143717031
private theorem box27686_16_gram1077_checked : box27686_16_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1075_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1077_run (by decide +kernel)

def box27686_16_gram1075 : Tree 12 := .split 3 0x403143a787a3 1 7 (-79948863757265) box27686_16_gram1076 box27686_16_gram1077
private theorem box27686_16_gram1075_checked : box27686_16_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1074_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1075_run box27686_16_gram1075_left_eq box27686_16_gram1075_right_eq box27686_16_gram1076_checked box27686_16_gram1077_checked

private def box27686_16_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1074_right.bind (run row27686Orientation.signs 4 0x3270507397537031))).map Grid.toRows)
private def box27686_16_gram1078_run0 : Option (Grid 12) := box27686_16_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1078_run0_eq : (box27686_16_gram1074_right.bind (run row27686Orientation.signs 4 0x3270507397537031)) = box27686_16_gram1078_run0 := by decide +kernel

private theorem box27686_16_gram1078_run : box27686_16_gram1074_right.bind (run row27686Orientation.signs 4 0x3270507397537031) = box27686_16_gram1078_run0 :=
  box27686_16_gram1078_run0_eq

private def box27686_16_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1078_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram1078_left : Option (Grid 12) := box27686_16_gram1078_leftRows.map Grid.ofRows
private theorem box27686_16_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1078_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram1078_left := by decide +kernel

private def box27686_16_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1078_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram1078_right : Option (Grid 12) := box27686_16_gram1078_rightRows.map Grid.ofRows
private theorem box27686_16_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1078_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram1078_right := by decide +kernel

private def box27686_16_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1078_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a65363525371a051705154315031327075a352736372537170515031984032a787a375a380737653914363725371a3414031327084a743a787a375a3a471a37153717031))).map Grid.toRows)
private def box27686_16_gram1079_run0 : Option (Grid 12) := box27686_16_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1079_run0_eq : (box27686_16_gram1078_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a65363525371a051705154315031327075a352736372537170515031984032a787a375a380737653914363725371a3414031327084a743a787a375a3a471a37153717031)) = box27686_16_gram1079_run0 := by decide +kernel

private def box27686_16_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1079_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a6536352))).map Grid.toRows)
private def box27686_16_gram1079_run32 : Option (Grid 12) := box27686_16_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1079_run32_eq : (box27686_16_gram1079_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a6536352)) = box27686_16_gram1079_run32 := by decide +kernel

private theorem box27686_16_gram1079_run : box27686_16_gram1078_left.bind (run row27686Orientation.signs 51 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a65363525371a051705154315031327075a352736372537170515031984032a787a375a380737653914363725371a3414031327084a743a787a375a3a471a37153717031) = box27686_16_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a65363525371a051705154315031327075a352736372537170515031984032a787a375a380737653914363725371a3414031327084a743a787a375a3a471a37153717031 box27686_16_gram1079_run0_eq (box27686_16_gram1079_run32_eq)

private def box27686_16_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1079_run32 0 0 1 10 (172297390731938) false).map Grid.toRows)
private def box27686_16_gram1079_left : Option (Grid 12) := box27686_16_gram1079_leftRows.map Grid.ofRows
private theorem box27686_16_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1079_run32 0 0 1 10 (172297390731938) false = box27686_16_gram1079_left := by decide +kernel

private def box27686_16_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1079_run32 0 0 1 10 (172297390731938) true).map Grid.toRows)
private def box27686_16_gram1079_right : Option (Grid 12) := box27686_16_gram1079_rightRows.map Grid.ofRows
private theorem box27686_16_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1079_run32 0 0 1 10 (172297390731938) true = box27686_16_gram1079_right := by decide +kernel

private def box27686_16_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1079_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a4517051a34154314031a621762132a0a9409740914043a761a590a376a275a1a471a051a621))).map Grid.toRows)
private def box27686_16_gram1080_run0 : Option (Grid 12) := box27686_16_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1080_run0_eq : (box27686_16_gram1079_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a4517051a34154314031a621762132a0a9409740914043a761a590a376a275a1a471a051a621)) = box27686_16_gram1080_run0 := by decide +kernel

private def box27686_16_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1080_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637575a3987396715371a3418621762197409140))).map Grid.toRows)
private def box27686_16_gram1080_run32 : Option (Grid 12) := box27686_16_gram1080_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1080_run32_eq : (box27686_16_gram1080_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637575a3987396715371a3418621762197409140)) = box27686_16_gram1080_run32 := by decide +kernel

private theorem box27686_16_gram1080_run : box27686_16_gram1079_left.bind (run row27686Orientation.signs 45 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a4517051a34154314031a621762132a0a9409740914043a761a590a376a275a1a471a051a621) = box27686_16_gram1080_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a4517051a34154314031a621762132a0a9409740914043a761a590a376a275a1a471a051a621 box27686_16_gram1080_run0_eq (box27686_16_gram1080_run32_eq)

def box27686_16_gram1080 : Tree 12 := .close 45 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a4517051a34154314031a621762132a0a9409740914043a761a590a376a275a1a471a051a621
private theorem box27686_16_gram1080_checked : box27686_16_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1079_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1080_run (by decide +kernel)

private def box27686_16_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1079_right.bind (run row27686Orientation.signs 32 0x96b898b69675867597a387a375a39573857387a185a15371a34186217621a940984097409540213084a743a732a721a761a5a67587a375a381a390a380a3a27376a270a287a182a180a1a471a451a051a341a031a621))).map Grid.toRows)
private def box27686_16_gram1081_run0 : Option (Grid 12) := box27686_16_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1081_run0_eq : (box27686_16_gram1079_right.bind (run row27686Orientation.signs 32 0x96b898b69675867597a387a375a39573857387a185a15371a34186217621a940984097409540213084a743a732a721a761a5a67587a375a381a390a380a3a27376a270a287a182a180a1a471a451a051a341a031a621)) = box27686_16_gram1081_run0 := by decide +kernel

private def box27686_16_gram1081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1081_run0.bind (run row27686Orientation.signs 11 0x96b898b69675867597a387a375a39573857387a185a1))).map Grid.toRows)
private def box27686_16_gram1081_run32 : Option (Grid 12) := box27686_16_gram1081_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1081_run32_eq : (box27686_16_gram1081_run0.bind (run row27686Orientation.signs 11 0x96b898b69675867597a387a375a39573857387a185a1)) = box27686_16_gram1081_run32 := by decide +kernel

private theorem box27686_16_gram1081_run : box27686_16_gram1079_right.bind (run row27686Orientation.signs 43 0x96b898b69675867597a387a375a39573857387a185a15371a34186217621a940984097409540213084a743a732a721a761a5a67587a375a381a390a380a3a27376a270a287a182a180a1a471a451a051a341a031a621) = box27686_16_gram1081_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b69675867597a387a375a39573857387a185a15371a34186217621a940984097409540213084a743a732a721a761a5a67587a375a381a390a380a3a27376a270a287a182a180a1a471a451a051a341a031a621 box27686_16_gram1081_run0_eq (box27686_16_gram1081_run32_eq)

def box27686_16_gram1081 : Tree 12 := .close 43 0x96b898b69675867597a387a375a39573857387a185a15371a34186217621a940984097409540213084a743a732a721a761a5a67587a375a381a390a380a3a27376a270a287a182a180a1a471a451a051a341a031a621
private theorem box27686_16_gram1081_checked : box27686_16_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1079_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1081_run (by decide +kernel)

def box27686_16_gram1079 : Tree 12 := .split 51 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a2732173a65363525371a051705154315031327075a352736372537170515031984032a787a375a380737653914363725371a3414031327084a743a787a375a3a471a37153717031 1 10 (172297390731938) box27686_16_gram1080 box27686_16_gram1081
private theorem box27686_16_gram1079_checked : box27686_16_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1078_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1079_run box27686_16_gram1079_left_eq box27686_16_gram1079_right_eq box27686_16_gram1080_checked box27686_16_gram1081_checked

private def box27686_16_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1078_right.bind (run row27686Orientation.signs 23 0x21a7a27382735273637275a3914376a25371a051a34140313270a94043a775a3a273a073a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram1082_run0 : Option (Grid 12) := box27686_16_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1082_run0_eq : (box27686_16_gram1078_right.bind (run row27686Orientation.signs 23 0x21a7a27382735273637275a3914376a25371a051a34140313270a94043a775a3a273a073a471a371537143717031)) = box27686_16_gram1082_run0 := by decide +kernel

private theorem box27686_16_gram1082_run : box27686_16_gram1078_right.bind (run row27686Orientation.signs 23 0x21a7a27382735273637275a3914376a25371a051a34140313270a94043a775a3a273a073a471a371537143717031) = box27686_16_gram1082_run0 :=
  box27686_16_gram1082_run0_eq

private def box27686_16_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1082_run0 0 0 1 10 (172297390731938) false).map Grid.toRows)
private def box27686_16_gram1082_left : Option (Grid 12) := box27686_16_gram1082_leftRows.map Grid.ofRows
private theorem box27686_16_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1082_run0 0 0 1 10 (172297390731938) false = box27686_16_gram1082_left := by decide +kernel

private def box27686_16_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1082_run0 0 0 1 10 (172297390731938) true).map Grid.toRows)
private def box27686_16_gram1082_right : Option (Grid 12) := box27686_16_gram1082_rightRows.map Grid.ofRows
private theorem box27686_16_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1082_run0 0 0 1 10 (172297390731938) true = box27686_16_gram1082_right := by decide +kernel

private def box27686_16_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1082_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a390a3a27321734031a62132a0a94061a5a2732173a65376539143904363525371a34132a0984084a743a732a7a67587a380a3a273527387a175a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1083_run0 : Option (Grid 12) := box27686_16_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1083_run0_eq : (box27686_16_gram1082_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a390a3a27321734031a62132a0a94061a5a2732173a65376539143904363525371a34132a0984084a743a732a7a67587a380a3a273527387a175a1a471a051a341)) = box27686_16_gram1083_run0 := by decide +kernel

private def box27686_16_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1083_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a3))).map Grid.toRows)
private def box27686_16_gram1083_run32 : Option (Grid 12) := box27686_16_gram1083_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1083_run32_eq : (box27686_16_gram1083_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a3)) = box27686_16_gram1083_run32 := by decide +kernel

private theorem box27686_16_gram1083_run : box27686_16_gram1082_left.bind (run row27686Orientation.signs 64 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a390a3a27321734031a62132a0a94061a5a2732173a65376539143904363525371a34132a0984084a743a732a7a67587a380a3a273527387a175a1a471a051a341) = box27686_16_gram1083_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a390a3a27321734031a62132a0a94061a5a2732173a65376539143904363525371a34132a0984084a743a732a7a67587a380a3a273527387a175a1a471a051a341 box27686_16_gram1083_run0_eq (box27686_16_gram1083_run32_eq)

def box27686_16_gram1083 : Tree 12 := .close 64 0x96b898b69873967186217621974086b921a761a590a381939873a2738273217391439671a3414031a621762132a0a9409740914043a732a721a761a597a387a390a3a27321734031a62132a0a94061a5a2732173a65376539143904363525371a34132a0984084a743a732a7a67587a380a3a273527387a175a1a471a051a341
private theorem box27686_16_gram1083_checked : box27686_16_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1082_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1083_run (by decide +kernel)

private def box27686_16_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1082_right.bind (run row27686Orientation.signs 32 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a186217621a321a94098409740213082103210b3a884a732a721a761a5a67587a375a381a321a390a380a3a273a653765370a2635253a182a180a1a471a341a931a031))).map Grid.toRows)
private def box27686_16_gram1084_run0 : Option (Grid 12) := box27686_16_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1084_run0_eq : (box27686_16_gram1082_right.bind (run row27686Orientation.signs 32 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a186217621a321a94098409740213082103210b3a884a732a721a761a5a67587a375a381a321a390a380a3a273a653765370a2635253a182a180a1a471a341a931a031)) = box27686_16_gram1084_run0 := by decide +kernel

private def box27686_16_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1084_run0.bind (run row27686Orientation.signs 17 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a18621))).map Grid.toRows)
private def box27686_16_gram1084_run32 : Option (Grid 12) := box27686_16_gram1084_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1084_run32_eq : (box27686_16_gram1084_run0.bind (run row27686Orientation.signs 17 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a18621)) = box27686_16_gram1084_run32 := by decide +kernel

private theorem box27686_16_gram1084_run : box27686_16_gram1082_right.bind (run row27686Orientation.signs 49 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a186217621a321a94098409740213082103210b3a884a732a721a761a5a67587a375a381a321a390a380a3a273a653765370a2635253a182a180a1a471a341a931a031) = box27686_16_gram1084_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a186217621a321a94098409740213082103210b3a884a732a721a761a5a67587a375a381a321a390a380a3a273a653765370a2635253a182a180a1a471a341a931a031 box27686_16_gram1084_run0_eq (box27686_16_gram1084_run32_eq)

def box27686_16_gram1084 : Tree 12 := .close 49 0x61b8b19898b691769675617597a395a375a381a371a3b193a9739873957353a186217621a321a94098409740213082103210b3a884a732a721a761a5a67587a375a381a321a390a380a3a273a653765370a2635253a182a180a1a471a341a931a031
private theorem box27686_16_gram1084_checked : box27686_16_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1082_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1084_run (by decide +kernel)

def box27686_16_gram1082 : Tree 12 := .split 23 0x21a7a27382735273637275a3914376a25371a051a34140313270a94043a775a3a273a073a471a371537143717031 1 10 (172297390731938) box27686_16_gram1083 box27686_16_gram1084
private theorem box27686_16_gram1082_checked : box27686_16_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1078_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1082_run box27686_16_gram1082_left_eq box27686_16_gram1082_right_eq box27686_16_gram1083_checked box27686_16_gram1084_checked

def box27686_16_gram1078 : Tree 12 := .split 4 0x3270507397537031 1 7 (-79948863757265) box27686_16_gram1079 box27686_16_gram1082
private theorem box27686_16_gram1078_checked : box27686_16_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1078_run box27686_16_gram1078_left_eq box27686_16_gram1078_right_eq box27686_16_gram1079_checked box27686_16_gram1082_checked

def box27686_16_gram1074 : Tree 12 := .split 4 0x95419230a4715471 3 7 (51741067376034) box27686_16_gram1075 box27686_16_gram1078
private theorem box27686_16_gram1074_checked : box27686_16_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1068_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1074_run box27686_16_gram1074_left_eq box27686_16_gram1074_right_eq box27686_16_gram1075_checked box27686_16_gram1078_checked

def box27686_16_gram1068 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram1069 box27686_16_gram1074
private theorem box27686_16_gram1068_checked : box27686_16_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1067_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1068_run box27686_16_gram1068_left_eq box27686_16_gram1068_right_eq box27686_16_gram1069_checked box27686_16_gram1074_checked

private def box27686_16_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1067_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram1085_run0 : Option (Grid 12) := box27686_16_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1085_run0_eq : (box27686_16_gram1067_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram1085_run0 := by decide +kernel

private theorem box27686_16_gram1085_run : box27686_16_gram1067_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram1085_run0 :=
  box27686_16_gram1085_run0_eq

def box27686_16_gram1085 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram1085_checked : box27686_16_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1067_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1085_run (by decide +kernel)

def box27686_16_gram1067 : Tree 12 := .split 1 0x75a3 1 10 (183840956603773) box27686_16_gram1068 box27686_16_gram1085
theorem box27686_16_gram1067_checked : box27686_16_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1047_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1067_run box27686_16_gram1067_left_eq box27686_16_gram1067_right_eq box27686_16_gram1068_checked box27686_16_gram1085_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

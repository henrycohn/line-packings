module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.Bounds

/-! # Gram checks for row 17501 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram0_right.bind (run row17501Orientation.signs 1 0x5396))).map Grid.toRows)
private def box17501_15_gram32_run0 : Option (Grid 12) := box17501_15_gram32_run0Rows.map Grid.ofRows
private theorem box17501_15_gram32_run0_eq : (box17501_15_gram0_right.bind (run row17501Orientation.signs 1 0x5396)) = box17501_15_gram32_run0 := by decide +kernel

private theorem box17501_15_gram32_run : box17501_15_gram0_right.bind (run row17501Orientation.signs 1 0x5396) = box17501_15_gram32_run0 :=
  box17501_15_gram32_run0_eq

private def box17501_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram32_run0 0 0 2 3 (87323216799632) false).map Grid.toRows)
private def box17501_15_gram32_left : Option (Grid 12) := box17501_15_gram32_leftRows.map Grid.ofRows
private theorem box17501_15_gram32_left_eq : splitChild? row17501Orientation.signs box17501_15_gram32_run0 0 0 2 3 (87323216799632) false = box17501_15_gram32_left := by decide +kernel

private def box17501_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram32_run0 0 0 2 3 (87323216799632) true).map Grid.toRows)
private def box17501_15_gram32_right : Option (Grid 12) := box17501_15_gram32_rightRows.map Grid.ofRows
private theorem box17501_15_gram32_right_eq : splitChild? row17501Orientation.signs box17501_15_gram32_run0 0 0 2 3 (87323216799632) true = box17501_15_gram32_right := by decide +kernel

private def box17501_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram32_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_15_gram33_run0 : Option (Grid 12) := box17501_15_gram33_run0Rows.map Grid.ofRows
private theorem box17501_15_gram33_run0_eq : (box17501_15_gram32_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_15_gram33_run0 := by decide +kernel

private theorem box17501_15_gram33_run : box17501_15_gram32_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_15_gram33_run0 :=
  box17501_15_gram33_run0_eq

private def box17501_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram33_run0 0 0 3 6 (-74831993377562) false).map Grid.toRows)
private def box17501_15_gram33_left : Option (Grid 12) := box17501_15_gram33_leftRows.map Grid.ofRows
private theorem box17501_15_gram33_left_eq : splitChild? row17501Orientation.signs box17501_15_gram33_run0 0 0 3 6 (-74831993377562) false = box17501_15_gram33_left := by decide +kernel

private def box17501_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram33_run0 0 0 3 6 (-74831993377562) true).map Grid.toRows)
private def box17501_15_gram33_right : Option (Grid 12) := box17501_15_gram33_rightRows.map Grid.ofRows
private theorem box17501_15_gram33_right_eq : splitChild? row17501Orientation.signs box17501_15_gram33_run0 0 0 3 6 (-74831993377562) true = box17501_15_gram33_right := by decide +kernel

private theorem box17501_15_gram34_run : box17501_15_gram33_left.bind (run row17501Orientation.signs 0 0x0) = box17501_15_gram33_left :=
  run_from_zero row17501Orientation.signs 0 box17501_15_gram33_left

private def box17501_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram33_left 0 0 2 3 (58599794376617) false).map Grid.toRows)
private def box17501_15_gram34_left : Option (Grid 12) := box17501_15_gram34_leftRows.map Grid.ofRows
private theorem box17501_15_gram34_left_eq : splitChild? row17501Orientation.signs box17501_15_gram33_left 0 0 2 3 (58599794376617) false = box17501_15_gram34_left := by decide +kernel

private def box17501_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram33_left 0 0 2 3 (58599794376617) true).map Grid.toRows)
private def box17501_15_gram34_right : Option (Grid 12) := box17501_15_gram34_rightRows.map Grid.ofRows
private theorem box17501_15_gram34_right_eq : splitChild? row17501Orientation.signs box17501_15_gram33_left 0 0 2 3 (58599794376617) true = box17501_15_gram34_right := by decide +kernel

private def box17501_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram34_left.bind (run row17501Orientation.signs 2 0x21305320))).map Grid.toRows)
private def box17501_15_gram35_run0 : Option (Grid 12) := box17501_15_gram35_run0Rows.map Grid.ofRows
private theorem box17501_15_gram35_run0_eq : (box17501_15_gram34_left.bind (run row17501Orientation.signs 2 0x21305320)) = box17501_15_gram35_run0 := by decide +kernel

private theorem box17501_15_gram35_run : box17501_15_gram34_left.bind (run row17501Orientation.signs 2 0x21305320) = box17501_15_gram35_run0 :=
  box17501_15_gram35_run0_eq

private def box17501_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram35_run0 0 0 3 6 (-97309804089542) false).map Grid.toRows)
private def box17501_15_gram35_left : Option (Grid 12) := box17501_15_gram35_leftRows.map Grid.ofRows
private theorem box17501_15_gram35_left_eq : splitChild? row17501Orientation.signs box17501_15_gram35_run0 0 0 3 6 (-97309804089542) false = box17501_15_gram35_left := by decide +kernel

private def box17501_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram35_run0 0 0 3 6 (-97309804089542) true).map Grid.toRows)
private def box17501_15_gram35_right : Option (Grid 12) := box17501_15_gram35_rightRows.map Grid.ofRows
private theorem box17501_15_gram35_right_eq : splitChild? row17501Orientation.signs box17501_15_gram35_run0 0 0 3 6 (-97309804089542) true = box17501_15_gram35_right := by decide +kernel

private def box17501_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram35_left.bind (run row17501Orientation.signs 4 0x6193918080329863))).map Grid.toRows)
private def box17501_15_gram36_run0 : Option (Grid 12) := box17501_15_gram36_run0Rows.map Grid.ofRows
private theorem box17501_15_gram36_run0_eq : (box17501_15_gram35_left.bind (run row17501Orientation.signs 4 0x6193918080329863)) = box17501_15_gram36_run0 := by decide +kernel

private theorem box17501_15_gram36_run : box17501_15_gram35_left.bind (run row17501Orientation.signs 4 0x6193918080329863) = box17501_15_gram36_run0 :=
  box17501_15_gram36_run0_eq

private def box17501_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram36_run0 0 0 2 3 (44238083165109) false).map Grid.toRows)
private def box17501_15_gram36_left : Option (Grid 12) := box17501_15_gram36_leftRows.map Grid.ofRows
private theorem box17501_15_gram36_left_eq : splitChild? row17501Orientation.signs box17501_15_gram36_run0 0 0 2 3 (44238083165109) false = box17501_15_gram36_left := by decide +kernel

private def box17501_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram36_run0 0 0 2 3 (44238083165109) true).map Grid.toRows)
private def box17501_15_gram36_right : Option (Grid 12) := box17501_15_gram36_rightRows.map Grid.ofRows
private theorem box17501_15_gram36_right_eq : splitChild? row17501Orientation.signs box17501_15_gram36_run0 0 0 2 3 (44238083165109) true = box17501_15_gram36_right := by decide +kernel

private def box17501_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram36_left.bind (run row17501Orientation.signs 32 0x8296426561549283986392439462645263428296426592839863924394626452634282964265928398639243634264329462645282964265986392639243946264526342643242656452643261329186426561546452614264328132513242656452514264325032432142535362432121305320))).map Grid.toRows)
private def box17501_15_gram37_run0 : Option (Grid 12) := box17501_15_gram37_run0Rows.map Grid.ofRows
private theorem box17501_15_gram37_run0_eq : (box17501_15_gram36_left.bind (run row17501Orientation.signs 32 0x8296426561549283986392439462645263428296426592839863924394626452634282964265928398639243634264329462645282964265986392639243946264526342643242656452643261329186426561546452614264328132513242656452514264325032432142535362432121305320)) = box17501_15_gram37_run0 := by decide +kernel

private def box17501_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram37_run0.bind (run row17501Orientation.signs 26 0x82964265615492839863924394626452634282964265928398639243946264526342829642659283986392436342643294626452))).map Grid.toRows)
private def box17501_15_gram37_run32 : Option (Grid 12) := box17501_15_gram37_run32Rows.map Grid.ofRows
private theorem box17501_15_gram37_run32_eq : (box17501_15_gram37_run0.bind (run row17501Orientation.signs 26 0x82964265615492839863924394626452634282964265928398639243946264526342829642659283986392436342643294626452)) = box17501_15_gram37_run32 := by decide +kernel

private theorem box17501_15_gram37_run : box17501_15_gram36_left.bind (run row17501Orientation.signs 58 0x8296426561549283986392439462645263428296426592839863924394626452634282964265928398639243634264329462645282964265986392639243946264526342643242656452643261329186426561546452614264328132513242656452514264325032432142535362432121305320) = box17501_15_gram37_run32 :=
  run_from_eq row17501Orientation.signs 32 26 0x8296426561549283986392439462645263428296426592839863924394626452634282964265928398639243634264329462645282964265986392639243946264526342643242656452643261329186426561546452614264328132513242656452514264325032432142535362432121305320 box17501_15_gram37_run0_eq (box17501_15_gram37_run32_eq)

private def box17501_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram37_run32 0 0 3 6 (-110728613924711) false).map Grid.toRows)
private def box17501_15_gram37_left : Option (Grid 12) := box17501_15_gram37_leftRows.map Grid.ofRows
private theorem box17501_15_gram37_left_eq : splitChild? row17501Orientation.signs box17501_15_gram37_run32 0 0 3 6 (-110728613924711) false = box17501_15_gram37_left := by decide +kernel

private def box17501_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram37_run32 0 0 3 6 (-110728613924711) true).map Grid.toRows)
private def box17501_15_gram37_right : Option (Grid 12) := box17501_15_gram37_rightRows.map Grid.ofRows
private theorem box17501_15_gram37_right_eq : splitChild? row17501Orientation.signs box17501_15_gram37_run32 0 0 3 6 (-110728613924711) true = box17501_15_gram37_right := by decide +kernel

private def box17501_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram37_left.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b5646154928376927182508270626452605285328032b681829697a54265928387b27692508295626452853264328032b281829697a5426581939283986391639562536264526432))).map Grid.toRows)
private def box17501_15_gram38_run0 : Option (Grid 12) := box17501_15_gram38_run0Rows.map Grid.ofRows
private theorem box17501_15_gram38_run0_eq : (box17501_15_gram37_left.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b5646154928376927182508270626452605285328032b681829697a54265928387b27692508295626452853264328032b281829697a5426581939283986391639562536264526432)) = box17501_15_gram38_run0 := by decide +kernel

private def box17501_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram38_run0.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b564615492837692))).map Grid.toRows)
private def box17501_15_gram38_run32 : Option (Grid 12) := box17501_15_gram38_run32Rows.map Grid.ofRows
private theorem box17501_15_gram38_run32_eq : (box17501_15_gram38_run0.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b564615492837692)) = box17501_15_gram38_run32 := by decide +kernel

private def box17501_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram38_run32.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a182718295626452))).map Grid.toRows)
private def box17501_15_gram38_run64 : Option (Grid 12) := box17501_15_gram38_run64Rows.map Grid.ofRows
private theorem box17501_15_gram38_run64_eq : (box17501_15_gram38_run32.bind (run row17501Orientation.signs 32 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a182718295626452)) = box17501_15_gram38_run64 := by decide +kernel

private def box17501_15_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram38_run64.bind (run row17501Orientation.signs 7 0x97a4978394737382743287b174a9))).map Grid.toRows)
private def box17501_15_gram38_run96 : Option (Grid 12) := box17501_15_gram38_run96Rows.map Grid.ofRows
private theorem box17501_15_gram38_run96_eq : (box17501_15_gram38_run64.bind (run row17501Orientation.signs 7 0x97a4978394737382743287b174a9)) = box17501_15_gram38_run96 := by decide +kernel

private theorem box17501_15_gram38_run : box17501_15_gram37_left.bind (run row17501Orientation.signs 103 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b5646154928376927182508270626452605285328032b681829697a54265928387b27692508295626452853264328032b281829697a5426581939283986391639562536264526432) = box17501_15_gram38_run96 :=
  run_from_eq row17501Orientation.signs 32 71 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b5646154928376927182508270626452605285328032b681829697a54265928387b27692508295626452853264328032b281829697a5426581939283986391639562536264526432 box17501_15_gram38_run0_eq (run_from_eq row17501Orientation.signs 32 39 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b564615492837692 box17501_15_gram38_run32_eq (run_from_eq row17501Orientation.signs 32 7 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a182718295626452 box17501_15_gram38_run64_eq (box17501_15_gram38_run96_eq)))

def box17501_15_gram38 : Tree 12 := .close 103 0x97a4978394737382743287b174a973a9948697a5a395a37571a484938193916397827382718295629462645275328432743287b161307395426571a481939283916397827382a18271829562645260527432643287b16130a2b78296948697a54265a8b4ba548193928391637382718250829562605285328432803287b17160613071208296b5646154928376927182508270626452605285328032b681829697a54265928387b27692508295626452853264328032b281829697a5426581939283986391639562536264526432
private theorem box17501_15_gram38_checked : box17501_15_gram38.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram38_run (by decide +kernel)

private def box17501_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram37_right.bind (run row17501Orientation.signs 5 0x10636052504240616130))).map Grid.toRows)
private def box17501_15_gram39_run0 : Option (Grid 12) := box17501_15_gram39_run0Rows.map Grid.ofRows
private theorem box17501_15_gram39_run0_eq : (box17501_15_gram37_right.bind (run row17501Orientation.signs 5 0x10636052504240616130)) = box17501_15_gram39_run0 := by decide +kernel

private theorem box17501_15_gram39_run : box17501_15_gram37_right.bind (run row17501Orientation.signs 5 0x10636052504240616130) = box17501_15_gram39_run0 :=
  box17501_15_gram39_run0_eq

def box17501_15_gram39 : Tree 12 := .close 5 0x10636052504240616130
private theorem box17501_15_gram39_checked : box17501_15_gram39.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram39_run (by decide +kernel)

def box17501_15_gram37 : Tree 12 := .split 58 0x8296426561549283986392439462645263428296426592839863924394626452634282964265928398639243634264329462645282964265986392639243946264526342643242656452643261329186426561546452614264328132513242656452514264325032432142535362432121305320 3 6 (-110728613924711) box17501_15_gram38 box17501_15_gram39
private theorem box17501_15_gram37_checked : box17501_15_gram37.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram37_run box17501_15_gram37_left_eq box17501_15_gram37_right_eq box17501_15_gram38_checked box17501_15_gram39_checked

private def box17501_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram36_right.bind (run row17501Orientation.signs 32 0x21b8b2a7b1a4a143ba72ba428132b281a2414321b287829681939863926391634253a2439243a143635243215320a3959453425353625321432150219180532051626132803242b150212130))).map Grid.toRows)
private def box17501_15_gram40_run0 : Option (Grid 12) := box17501_15_gram40_run0Rows.map Grid.ofRows
private theorem box17501_15_gram40_run0_eq : (box17501_15_gram36_right.bind (run row17501Orientation.signs 32 0x21b8b2a7b1a4a143ba72ba428132b281a2414321b287829681939863926391634253a2439243a143635243215320a3959453425353625321432150219180532051626132803242b150212130)) = box17501_15_gram40_run0 := by decide +kernel

private def box17501_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram40_run0.bind (run row17501Orientation.signs 6 0x21b8b2a7b1a4a143ba72ba42))).map Grid.toRows)
private def box17501_15_gram40_run32 : Option (Grid 12) := box17501_15_gram40_run32Rows.map Grid.ofRows
private theorem box17501_15_gram40_run32_eq : (box17501_15_gram40_run0.bind (run row17501Orientation.signs 6 0x21b8b2a7b1a4a143ba72ba42)) = box17501_15_gram40_run32 := by decide +kernel

private theorem box17501_15_gram40_run : box17501_15_gram36_right.bind (run row17501Orientation.signs 38 0x21b8b2a7b1a4a143ba72ba428132b281a2414321b287829681939863926391634253a2439243a143635243215320a3959453425353625321432150219180532051626132803242b150212130) = box17501_15_gram40_run32 :=
  run_from_eq row17501Orientation.signs 32 6 0x21b8b2a7b1a4a143ba72ba428132b281a2414321b287829681939863926391634253a2439243a143635243215320a3959453425353625321432150219180532051626132803242b150212130 box17501_15_gram40_run0_eq (box17501_15_gram40_run32_eq)

def box17501_15_gram40 : Tree 12 := .close 38 0x21b8b2a7b1a4a143ba72ba428132b281a2414321b287829681939863926391634253a2439243a143635243215320a3959453425353625321432150219180532051626132803242b150212130
private theorem box17501_15_gram40_checked : box17501_15_gram40.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram40_run (by decide +kernel)

def box17501_15_gram36 : Tree 12 := .split 4 0x6193918080329863 2 3 (44238083165109) box17501_15_gram37 box17501_15_gram40
private theorem box17501_15_gram36_checked : box17501_15_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram36_run box17501_15_gram36_left_eq box17501_15_gram36_right_eq box17501_15_gram37_checked box17501_15_gram40_checked

private def box17501_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram35_right.bind (run row17501Orientation.signs 21 0x503151305031513050315130503151305031513050315132518285325032829692635362539692839863))).map Grid.toRows)
private def box17501_15_gram41_run0 : Option (Grid 12) := box17501_15_gram41_run0Rows.map Grid.ofRows
private theorem box17501_15_gram41_run0_eq : (box17501_15_gram35_right.bind (run row17501Orientation.signs 21 0x503151305031513050315130503151305031513050315132518285325032829692635362539692839863)) = box17501_15_gram41_run0 := by decide +kernel

private theorem box17501_15_gram41_run : box17501_15_gram35_right.bind (run row17501Orientation.signs 21 0x503151305031513050315130503151305031513050315132518285325032829692635362539692839863) = box17501_15_gram41_run0 :=
  box17501_15_gram41_run0_eq

private def box17501_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram41_run0 0 0 2 3 (44238083165109) false).map Grid.toRows)
private def box17501_15_gram41_left : Option (Grid 12) := box17501_15_gram41_leftRows.map Grid.ofRows
private theorem box17501_15_gram41_left_eq : splitChild? row17501Orientation.signs box17501_15_gram41_run0 0 0 2 3 (44238083165109) false = box17501_15_gram41_left := by decide +kernel

private def box17501_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram41_run0 0 0 2 3 (44238083165109) true).map Grid.toRows)
private def box17501_15_gram41_right : Option (Grid 12) := box17501_15_gram41_rightRows.map Grid.ofRows
private theorem box17501_15_gram41_right_eq : splitChild? row17501Orientation.signs box17501_15_gram41_run0 0 0 2 3 (44238083165109) true = box17501_15_gram41_right := by decide +kernel

private def box17501_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram41_left.bind (run row17501Orientation.signs 13 0x1032325121606130513061832153536260528132503151305320))).map Grid.toRows)
private def box17501_15_gram42_run0 : Option (Grid 12) := box17501_15_gram42_run0Rows.map Grid.ofRows
private theorem box17501_15_gram42_run0_eq : (box17501_15_gram41_left.bind (run row17501Orientation.signs 13 0x1032325121606130513061832153536260528132503151305320)) = box17501_15_gram42_run0 := by decide +kernel

private theorem box17501_15_gram42_run : box17501_15_gram41_left.bind (run row17501Orientation.signs 13 0x1032325121606130513061832153536260528132503151305320) = box17501_15_gram42_run0 :=
  box17501_15_gram42_run0_eq

def box17501_15_gram42 : Tree 12 := .close 13 0x1032325121606130513061832153536260528132503151305320
private theorem box17501_15_gram42_checked : box17501_15_gram42.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram42_run (by decide +kernel)

private def box17501_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram41_right.bind (run row17501Orientation.signs 1 0x5320))).map Grid.toRows)
private def box17501_15_gram43_run0 : Option (Grid 12) := box17501_15_gram43_run0Rows.map Grid.ofRows
private theorem box17501_15_gram43_run0_eq : (box17501_15_gram41_right.bind (run row17501Orientation.signs 1 0x5320)) = box17501_15_gram43_run0 := by decide +kernel

private theorem box17501_15_gram43_run : box17501_15_gram41_right.bind (run row17501Orientation.signs 1 0x5320) = box17501_15_gram43_run0 :=
  box17501_15_gram43_run0_eq

def box17501_15_gram43 : Tree 12 := .close 1 0x5320
private theorem box17501_15_gram43_checked : box17501_15_gram43.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram43_run (by decide +kernel)

def box17501_15_gram41 : Tree 12 := .split 21 0x503151305031513050315130503151305031513050315132518285325032829692635362539692839863 2 3 (44238083165109) box17501_15_gram42 box17501_15_gram43
private theorem box17501_15_gram41_checked : box17501_15_gram41.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram41_run box17501_15_gram41_left_eq box17501_15_gram41_right_eq box17501_15_gram42_checked box17501_15_gram43_checked

def box17501_15_gram35 : Tree 12 := .split 2 0x21305320 3 6 (-97309804089542) box17501_15_gram36 box17501_15_gram41
private theorem box17501_15_gram35_checked : box17501_15_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram35_run box17501_15_gram35_left_eq box17501_15_gram35_right_eq box17501_15_gram36_checked box17501_15_gram41_checked

private def box17501_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_15_gram44_run0 : Option (Grid 12) := box17501_15_gram44_run0Rows.map Grid.ofRows
private theorem box17501_15_gram44_run0_eq : (box17501_15_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_15_gram44_run0 := by decide +kernel

private theorem box17501_15_gram44_run : box17501_15_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_15_gram44_run0 :=
  box17501_15_gram44_run0_eq

def box17501_15_gram44 : Tree 12 := .close 3 0x324143212130
private theorem box17501_15_gram44_checked : box17501_15_gram44.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram44_run (by decide +kernel)

def box17501_15_gram34 : Tree 12 := .split 0 0x0 2 3 (58599794376617) box17501_15_gram35 box17501_15_gram44
private theorem box17501_15_gram34_checked : box17501_15_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram34_run box17501_15_gram34_left_eq box17501_15_gram34_right_eq box17501_15_gram35_checked box17501_15_gram44_checked

private def box17501_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_15_gram45_run0 : Option (Grid 12) := box17501_15_gram45_run0Rows.map Grid.ofRows
private theorem box17501_15_gram45_run0_eq : (box17501_15_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_15_gram45_run0 := by decide +kernel

private theorem box17501_15_gram45_run : box17501_15_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_15_gram45_run0 :=
  box17501_15_gram45_run0_eq

def box17501_15_gram45 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_15_gram45_checked : box17501_15_gram45.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram45_run (by decide +kernel)

def box17501_15_gram33 : Tree 12 := .split 1 0x2130 3 6 (-74831993377562) box17501_15_gram34 box17501_15_gram45
private theorem box17501_15_gram33_checked : box17501_15_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram33_run box17501_15_gram33_left_eq box17501_15_gram33_right_eq box17501_15_gram34_checked box17501_15_gram45_checked

private def box17501_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram32_right.bind (run row17501Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box17501_15_gram46_run0 : Option (Grid 12) := box17501_15_gram46_run0Rows.map Grid.ofRows
private theorem box17501_15_gram46_run0_eq : (box17501_15_gram32_right.bind (run row17501Orientation.signs 2 0x32412130)) = box17501_15_gram46_run0 := by decide +kernel

private theorem box17501_15_gram46_run : box17501_15_gram32_right.bind (run row17501Orientation.signs 2 0x32412130) = box17501_15_gram46_run0 :=
  box17501_15_gram46_run0_eq

def box17501_15_gram46 : Tree 12 := .close 2 0x32412130
private theorem box17501_15_gram46_checked : box17501_15_gram46.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram46_run (by decide +kernel)

def box17501_15_gram32 : Tree 12 := .split 1 0x5396 2 3 (87323216799632) box17501_15_gram33 box17501_15_gram46
theorem box17501_15_gram32_checked : box17501_15_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram32_run box17501_15_gram32_left_eq box17501_15_gram32_right_eq box17501_15_gram33_checked box17501_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_3_gram187_run : box36653_3_gram109_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram109_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram109_right

private def box36653_3_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram109_right 0 0 0 5 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram187_left : Option (Grid 11) := box36653_3_gram187_leftRows.map Grid.ofRows
private theorem box36653_3_gram187_left_eq : splitChild? row36653Orientation.signs box36653_3_gram109_right 0 0 0 5 (144482044541165) false = box36653_3_gram187_left := by decide +kernel

private def box36653_3_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram109_right 0 0 0 5 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram187_right : Option (Grid 11) := box36653_3_gram187_rightRows.map Grid.ofRows
private theorem box36653_3_gram187_right_eq : splitChild? row36653Orientation.signs box36653_3_gram109_right 0 0 0 5 (144482044541165) true = box36653_3_gram187_right := by decide +kernel

private def box36653_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram187_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram188_run0 : Option (Grid 11) := box36653_3_gram188_run0Rows.map Grid.ofRows
private theorem box36653_3_gram188_run0_eq : (box36653_3_gram187_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram188_run0 := by decide +kernel

private theorem box36653_3_gram188_run : box36653_3_gram187_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram188_run0 :=
  box36653_3_gram188_run0_eq

private def box36653_3_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram188_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram188_left : Option (Grid 11) := box36653_3_gram188_leftRows.map Grid.ofRows
private theorem box36653_3_gram188_left_eq : splitChild? row36653Orientation.signs box36653_3_gram188_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram188_left := by decide +kernel

private def box36653_3_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram188_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram188_right : Option (Grid 11) := box36653_3_gram188_rightRows.map Grid.ofRows
private theorem box36653_3_gram188_right_eq : splitChild? row36653Orientation.signs box36653_3_gram188_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram188_right := by decide +kernel

private theorem box36653_3_gram189_run : box36653_3_gram188_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram188_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram188_left

private def box36653_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram188_left 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram189_left : Option (Grid 11) := box36653_3_gram189_leftRows.map Grid.ofRows
private theorem box36653_3_gram189_left_eq : splitChild? row36653Orientation.signs box36653_3_gram188_left 0 0 0 8 (41571745234831) false = box36653_3_gram189_left := by decide +kernel

private def box36653_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram188_left 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram189_right : Option (Grid 11) := box36653_3_gram189_rightRows.map Grid.ofRows
private theorem box36653_3_gram189_right_eq : splitChild? row36653Orientation.signs box36653_3_gram188_left 0 0 0 8 (41571745234831) true = box36653_3_gram189_right := by decide +kernel

private def box36653_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram189_left.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a0526032652053103210a2856085a0836582318082508150))).map Grid.toRows)
private def box36653_3_gram190_run0 : Option (Grid 11) := box36653_3_gram190_run0Rows.map Grid.ofRows
private theorem box36653_3_gram190_run0_eq : (box36653_3_gram189_left.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a0526032652053103210a2856085a0836582318082508150)) = box36653_3_gram190_run0 := by decide +kernel

private def box36653_3_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run0.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a052603265205310))).map Grid.toRows)
private def box36653_3_gram190_run8 : Option (Grid 11) := box36653_3_gram190_run8Rows.map Grid.ofRows
private theorem box36653_3_gram190_run8_eq : (box36653_3_gram190_run0.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a052603265205310)) = box36653_3_gram190_run8 := by decide +kernel

private def box36653_3_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run8.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380))).map Grid.toRows)
private def box36653_3_gram190_run16 : Option (Grid 11) := box36653_3_gram190_run16Rows.map Grid.ofRows
private theorem box36653_3_gram190_run16_eq : (box36653_3_gram190_run8.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380)) = box36653_3_gram190_run16 := by decide +kernel

private def box36653_3_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run16.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a36565323250))).map Grid.toRows)
private def box36653_3_gram190_run24 : Option (Grid 11) := box36653_3_gram190_run24Rows.map Grid.ofRows
private theorem box36653_3_gram190_run24_eq : (box36653_3_gram190_run16.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a36565323250)) = box36653_3_gram190_run24 := by decide +kernel

private def box36653_3_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run24.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a68565326032))).map Grid.toRows)
private def box36653_3_gram190_run32 : Option (Grid 11) := box36653_3_gram190_run32Rows.map Grid.ofRows
private theorem box36653_3_gram190_run32_eq : (box36653_3_gram190_run24.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a68565326032)) = box36653_3_gram190_run32 := by decide +kernel

private def box36653_3_gram190_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run32.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a0548081403210316561844051))).map Grid.toRows)
private def box36653_3_gram190_run40 : Option (Grid 11) := box36653_3_gram190_run40Rows.map Grid.ofRows
private theorem box36653_3_gram190_run40_eq : (box36653_3_gram190_run32.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a0548081403210316561844051)) = box36653_3_gram190_run40 := by decide +kernel

private def box36653_3_gram190_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run40.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251))).map Grid.toRows)
private def box36653_3_gram190_run48 : Option (Grid 11) := box36653_3_gram190_run48Rows.map Grid.ofRows
private theorem box36653_3_gram190_run48_eq : (box36653_3_gram190_run40.bind (run row36653Orientation.signs 8 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251)) = box36653_3_gram190_run48 := by decide +kernel

private def box36653_3_gram190_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run48.bind (run row36653Orientation.signs 8 0x6540542054104286408660846532603240516480645054203210))).map Grid.toRows)
private def box36653_3_gram190_run56 : Option (Grid 11) := box36653_3_gram190_run56Rows.map Grid.ofRows
private theorem box36653_3_gram190_run56_eq : (box36653_3_gram190_run48.bind (run row36653Orientation.signs 8 0x6540542054104286408660846532603240516480645054203210)) = box36653_3_gram190_run56 := by decide +kernel

private def box36653_3_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram190_run56.bind (run row36653Orientation.signs 5 0x65405420541042864086))).map Grid.toRows)
private def box36653_3_gram190_run64 : Option (Grid 11) := box36653_3_gram190_run64Rows.map Grid.ofRows
private theorem box36653_3_gram190_run64_eq : (box36653_3_gram190_run56.bind (run row36653Orientation.signs 5 0x65405420541042864086)) = box36653_3_gram190_run64 := by decide +kernel

private theorem box36653_3_gram190_run : box36653_3_gram189_left.bind (run row36653Orientation.signs 69 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a0526032652053103210a2856085a0836582318082508150) = box36653_3_gram190_run64 :=
  run_from_eq row36653Orientation.signs 8 61 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a0526032652053103210a2856085a0836582318082508150 box36653_3_gram190_run0_eq (run_from_eq row36653Orientation.signs 8 53 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a052603265205310 box36653_3_gram190_run8_eq (run_from_eq row36653Orientation.signs 8 45 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380 box36653_3_gram190_run16_eq (run_from_eq row36653Orientation.signs 8 37 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a36565323250 box36653_3_gram190_run24_eq (run_from_eq row36653Orientation.signs 8 29 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a68565326032 box36653_3_gram190_run32_eq (run_from_eq row36653Orientation.signs 8 21 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a0548081403210316561844051 box36653_3_gram190_run40_eq (run_from_eq row36653Orientation.signs 8 13 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251 box36653_3_gram190_run48_eq (run_from_eq row36653Orientation.signs 8 5 0x6540542054104286408660846532603240516480645054203210 box36653_3_gram190_run56_eq (box36653_3_gram190_run64_eq))))))))

def box36653_3_gram190 : Tree 11 := .close 69 0x654054205410428640866084653260324051648064505420321042863165618460846532603254a14251405164a054808140321031656184405164a05480405154806120a685653260324051325053a854a6a685a3656532325053a8a365652053a8a68560856580a380a1806520a0856085a0526032652053103210a2856085a0836582318082508150
private theorem box36653_3_gram190_checked : box36653_3_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram189_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram190_run (by decide +kernel)

private theorem box36653_3_gram191_run : box36653_3_gram189_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram189_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram189_right

private def box36653_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram189_right 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram191_left : Option (Grid 11) := box36653_3_gram191_leftRows.map Grid.ofRows
private theorem box36653_3_gram191_left_eq : splitChild? row36653Orientation.signs box36653_3_gram189_right 0 0 0 5 (118754469714581) false = box36653_3_gram191_left := by decide +kernel

private def box36653_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram189_right 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram191_right : Option (Grid 11) := box36653_3_gram191_rightRows.map Grid.ofRows
private theorem box36653_3_gram191_right_eq : splitChild? row36653Orientation.signs box36653_3_gram189_right 0 0 0 5 (118754469714581) true = box36653_3_gram191_right := by decide +kernel

private def box36653_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram191_left.bind (run row36653Orientation.signs 7 0x5310a052a2853180825081502150))).map Grid.toRows)
private def box36653_3_gram192_run0 : Option (Grid 11) := box36653_3_gram192_run0Rows.map Grid.ofRows
private theorem box36653_3_gram192_run0_eq : (box36653_3_gram191_left.bind (run row36653Orientation.signs 7 0x5310a052a2853180825081502150)) = box36653_3_gram192_run0 := by decide +kernel

private theorem box36653_3_gram192_run : box36653_3_gram191_left.bind (run row36653Orientation.signs 7 0x5310a052a2853180825081502150) = box36653_3_gram192_run0 :=
  box36653_3_gram192_run0_eq

private def box36653_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram192_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram192_left : Option (Grid 11) := box36653_3_gram192_leftRows.map Grid.ofRows
private theorem box36653_3_gram192_left_eq : splitChild? row36653Orientation.signs box36653_3_gram192_run0 0 0 0 8 (67299320061414) false = box36653_3_gram192_left := by decide +kernel

private def box36653_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram192_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram192_right : Option (Grid 11) := box36653_3_gram192_rightRows.map Grid.ofRows
private theorem box36653_3_gram192_right_eq : splitChild? row36653Orientation.signs box36653_3_gram192_run0 0 0 0 8 (67299320061414) true = box36653_3_gram192_right := by decide +kernel

private def box36653_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram192_left.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210a085a08354a140515480a18031808150))).map Grid.toRows)
private def box36653_3_gram193_run0 : Option (Grid 11) := box36653_3_gram193_run0Rows.map Grid.ofRows
private theorem box36653_3_gram193_run0_eq : (box36653_3_gram192_left.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210a085a08354a140515480a18031808150)) = box36653_3_gram193_run0 := by decide +kernel

private def box36653_3_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram193_run0.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210))).map Grid.toRows)
private def box36653_3_gram193_run8 : Option (Grid 11) := box36653_3_gram193_run8Rows.map Grid.ofRows
private theorem box36653_3_gram193_run8_eq : (box36653_3_gram193_run0.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210)) = box36653_3_gram193_run8 := by decide +kernel

private def box36653_3_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram193_run8.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380))).map Grid.toRows)
private def box36653_3_gram193_run16 : Option (Grid 11) := box36653_3_gram193_run16Rows.map Grid.ofRows
private theorem box36653_3_gram193_run16_eq : (box36653_3_gram193_run8.bind (run row36653Orientation.signs 8 0x8043436264324251405154a0a4804380)) = box36653_3_gram193_run16 := by decide +kernel

private theorem box36653_3_gram193_run : box36653_3_gram192_left.bind (run row36653Orientation.signs 24 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210a085a08354a140515480a18031808150) = box36653_3_gram193_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210a085a08354a140515480a18031808150 box36653_3_gram193_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210 box36653_3_gram193_run8_eq (box36653_3_gram193_run16_eq))

def box36653_3_gram193 : Tree 11 := .close 24 0x8043436264324251405154a0a4804380215050a880a5a08340515480a3803210a085a08354a140515480a18031808150
private theorem box36653_3_gram193_checked : box36653_3_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram193_run (by decide +kernel)

private def box36653_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram192_right.bind (run row36653Orientation.signs 8 0xa085a083a340853053a8a3844380a083405154805380))).map Grid.toRows)
private def box36653_3_gram194_run0 : Option (Grid 11) := box36653_3_gram194_run0Rows.map Grid.ofRows
private theorem box36653_3_gram194_run0_eq : (box36653_3_gram192_right.bind (run row36653Orientation.signs 8 0xa085a083a340853053a8a3844380a083405154805380)) = box36653_3_gram194_run0 := by decide +kernel

private def box36653_3_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram194_run0.bind (run row36653Orientation.signs 3 0xa085a083a340))).map Grid.toRows)
private def box36653_3_gram194_run8 : Option (Grid 11) := box36653_3_gram194_run8Rows.map Grid.ofRows
private theorem box36653_3_gram194_run8_eq : (box36653_3_gram194_run0.bind (run row36653Orientation.signs 3 0xa085a083a340)) = box36653_3_gram194_run8 := by decide +kernel

private theorem box36653_3_gram194_run : box36653_3_gram192_right.bind (run row36653Orientation.signs 11 0xa085a083a340853053a8a3844380a083405154805380) = box36653_3_gram194_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a083a340853053a8a3844380a083405154805380 box36653_3_gram194_run0_eq (box36653_3_gram194_run8_eq)

def box36653_3_gram194 : Tree 11 := .close 11 0xa085a083a340853053a8a3844380a083405154805380
private theorem box36653_3_gram194_checked : box36653_3_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram192_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram194_run (by decide +kernel)

def box36653_3_gram192 : Tree 11 := .split 7 0x5310a052a2853180825081502150 0 8 (67299320061414) box36653_3_gram193 box36653_3_gram194
private theorem box36653_3_gram192_checked : box36653_3_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram191_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram192_run box36653_3_gram192_left_eq box36653_3_gram192_right_eq box36653_3_gram193_checked box36653_3_gram194_checked

private def box36653_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram191_right.bind (run row36653Orientation.signs 7 0xa0525310a2854051318082508150))).map Grid.toRows)
private def box36653_3_gram195_run0 : Option (Grid 11) := box36653_3_gram195_run0Rows.map Grid.ofRows
private theorem box36653_3_gram195_run0_eq : (box36653_3_gram191_right.bind (run row36653Orientation.signs 7 0xa0525310a2854051318082508150)) = box36653_3_gram195_run0 := by decide +kernel

private theorem box36653_3_gram195_run : box36653_3_gram191_right.bind (run row36653Orientation.signs 7 0xa0525310a2854051318082508150) = box36653_3_gram195_run0 :=
  box36653_3_gram195_run0_eq

private def box36653_3_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram195_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram195_left : Option (Grid 11) := box36653_3_gram195_leftRows.map Grid.ofRows
private theorem box36653_3_gram195_left_eq : splitChild? row36653Orientation.signs box36653_3_gram195_run0 0 0 0 8 (67299320061414) false = box36653_3_gram195_left := by decide +kernel

private def box36653_3_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram195_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram195_right : Option (Grid 11) := box36653_3_gram195_rightRows.map Grid.ofRows
private theorem box36653_3_gram195_right_eq : splitChild? row36653Orientation.signs box36653_3_gram195_run0 0 0 0 8 (67299320061414) true = box36653_3_gram195_right := by decide +kernel

private def box36653_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram195_left.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210a085a083405154805380a18031808150))).map Grid.toRows)
private def box36653_3_gram196_run0 : Option (Grid 11) := box36653_3_gram196_run0Rows.map Grid.ofRows
private theorem box36653_3_gram196_run0_eq : (box36653_3_gram195_left.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210a085a083405154805380a18031808150)) = box36653_3_gram196_run0 := by decide +kernel

private def box36653_3_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram196_run0.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210))).map Grid.toRows)
private def box36653_3_gram196_run8 : Option (Grid 11) := box36653_3_gram196_run8Rows.map Grid.ofRows
private theorem box36653_3_gram196_run8_eq : (box36653_3_gram196_run0.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210)) = box36653_3_gram196_run8 := by decide +kernel

private def box36653_3_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram196_run8.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a3404210))).map Grid.toRows)
private def box36653_3_gram196_run16 : Option (Grid 11) := box36653_3_gram196_run16Rows.map Grid.ofRows
private theorem box36653_3_gram196_run16_eq : (box36653_3_gram196_run8.bind (run row36653Orientation.signs 8 0x20a4a254a083546342636453653254a1a4804380a18042503250a3404210)) = box36653_3_gram196_run16 := by decide +kernel

private def box36653_3_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram196_run16.bind (run row36653Orientation.signs 7 0x20a4a254a0835463426364536532))).map Grid.toRows)
private def box36653_3_gram196_run24 : Option (Grid 11) := box36653_3_gram196_run24Rows.map Grid.ofRows
private theorem box36653_3_gram196_run24_eq : (box36653_3_gram196_run16.bind (run row36653Orientation.signs 7 0x20a4a254a0835463426364536532)) = box36653_3_gram196_run24 := by decide +kernel

private theorem box36653_3_gram196_run : box36653_3_gram195_left.bind (run row36653Orientation.signs 31 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210a085a083405154805380a18031808150) = box36653_3_gram196_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210a085a083405154805380a18031808150 box36653_3_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210 box36653_3_gram196_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x20a4a254a083546342636453653254a1a4804380a18042503250a3404210 box36653_3_gram196_run16_eq (box36653_3_gram196_run24_eq)))

def box36653_3_gram196 : Tree 11 := .close 31 0x20a4a254a083546342636453653254a1a4804380a18042503250a340421053a8a38454a14051a480548043803210a085a083405154805380a18031808150
private theorem box36653_3_gram196_checked : box36653_3_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram196_run (by decide +kernel)

private def box36653_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram195_right.bind (run row36653Orientation.signs 8 0x853053a8a340405154804380a083405154805380))).map Grid.toRows)
private def box36653_3_gram197_run0 : Option (Grid 11) := box36653_3_gram197_run0Rows.map Grid.ofRows
private theorem box36653_3_gram197_run0_eq : (box36653_3_gram195_right.bind (run row36653Orientation.signs 8 0x853053a8a340405154804380a083405154805380)) = box36653_3_gram197_run0 := by decide +kernel

private def box36653_3_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram197_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_3_gram197_run8 : Option (Grid 11) := box36653_3_gram197_run8Rows.map Grid.ofRows
private theorem box36653_3_gram197_run8_eq : (box36653_3_gram197_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_3_gram197_run8 := by decide +kernel

private theorem box36653_3_gram197_run : box36653_3_gram195_right.bind (run row36653Orientation.signs 10 0x853053a8a340405154804380a083405154805380) = box36653_3_gram197_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a340405154804380a083405154805380 box36653_3_gram197_run0_eq (box36653_3_gram197_run8_eq)

def box36653_3_gram197 : Tree 11 := .close 10 0x853053a8a340405154804380a083405154805380
private theorem box36653_3_gram197_checked : box36653_3_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram197_run (by decide +kernel)

def box36653_3_gram195 : Tree 11 := .split 7 0xa0525310a2854051318082508150 0 8 (67299320061414) box36653_3_gram196 box36653_3_gram197
private theorem box36653_3_gram195_checked : box36653_3_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram191_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram195_run box36653_3_gram195_left_eq box36653_3_gram195_right_eq box36653_3_gram196_checked box36653_3_gram197_checked

def box36653_3_gram191 : Tree 11 := .split 0 0x0 0 5 (118754469714581) box36653_3_gram192 box36653_3_gram195
private theorem box36653_3_gram191_checked : box36653_3_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram191_run box36653_3_gram191_left_eq box36653_3_gram191_right_eq box36653_3_gram192_checked box36653_3_gram195_checked

def box36653_3_gram189 : Tree 11 := .split 0 0x0 0 8 (41571745234831) box36653_3_gram190 box36653_3_gram191
private theorem box36653_3_gram189_checked : box36653_3_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram188_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram189_run box36653_3_gram189_left_eq box36653_3_gram189_right_eq box36653_3_gram190_checked box36653_3_gram191_checked

private def box36653_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram188_right.bind (run row36653Orientation.signs 8 0xa15454a1a1546032321042514051548031404051548040515480405154a8))).map Grid.toRows)
private def box36653_3_gram198_run0 : Option (Grid 11) := box36653_3_gram198_run0Rows.map Grid.ofRows
private theorem box36653_3_gram198_run0_eq : (box36653_3_gram188_right.bind (run row36653Orientation.signs 8 0xa15454a1a1546032321042514051548031404051548040515480405154a8)) = box36653_3_gram198_run0 := by decide +kernel

private def box36653_3_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram198_run0.bind (run row36653Orientation.signs 7 0xa15454a1a1546032321042514051))).map Grid.toRows)
private def box36653_3_gram198_run8 : Option (Grid 11) := box36653_3_gram198_run8Rows.map Grid.ofRows
private theorem box36653_3_gram198_run8_eq : (box36653_3_gram198_run0.bind (run row36653Orientation.signs 7 0xa15454a1a1546032321042514051)) = box36653_3_gram198_run8 := by decide +kernel

private theorem box36653_3_gram198_run : box36653_3_gram188_right.bind (run row36653Orientation.signs 15 0xa15454a1a1546032321042514051548031404051548040515480405154a8) = box36653_3_gram198_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa15454a1a1546032321042514051548031404051548040515480405154a8 box36653_3_gram198_run0_eq (box36653_3_gram198_run8_eq)

private def box36653_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram198_run8 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram198_left : Option (Grid 11) := box36653_3_gram198_leftRows.map Grid.ofRows
private theorem box36653_3_gram198_left_eq : splitChild? row36653Orientation.signs box36653_3_gram198_run8 0 0 0 8 (41571745234831) false = box36653_3_gram198_left := by decide +kernel

private def box36653_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram198_run8 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram198_right : Option (Grid 11) := box36653_3_gram198_rightRows.map Grid.ofRows
private theorem box36653_3_gram198_right_eq : splitChild? row36653Orientation.signs box36653_3_gram198_run8 0 0 0 8 (41571745234831) true = box36653_3_gram198_right := by decide +kernel

private def box36653_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram198_left.bind (run row36653Orientation.signs 8 0x84606420428682656084603240515480645082508540654064304230652032106085658254a1405154804380318082508150))).map Grid.toRows)
private def box36653_3_gram199_run0 : Option (Grid 11) := box36653_3_gram199_run0Rows.map Grid.ofRows
private theorem box36653_3_gram199_run0_eq : (box36653_3_gram198_left.bind (run row36653Orientation.signs 8 0x84606420428682656084603240515480645082508540654064304230652032106085658254a1405154804380318082508150)) = box36653_3_gram199_run0 := by decide +kernel

private def box36653_3_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram199_run0.bind (run row36653Orientation.signs 8 0x84606420428682656084603240515480645082508540654064304230652032106085))).map Grid.toRows)
private def box36653_3_gram199_run8 : Option (Grid 11) := box36653_3_gram199_run8Rows.map Grid.ofRows
private theorem box36653_3_gram199_run8_eq : (box36653_3_gram199_run0.bind (run row36653Orientation.signs 8 0x84606420428682656084603240515480645082508540654064304230652032106085)) = box36653_3_gram199_run8 := by decide +kernel

private def box36653_3_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram199_run8.bind (run row36653Orientation.signs 8 0x846064204286826560846032405154806450))).map Grid.toRows)
private def box36653_3_gram199_run16 : Option (Grid 11) := box36653_3_gram199_run16Rows.map Grid.ofRows
private theorem box36653_3_gram199_run16_eq : (box36653_3_gram199_run8.bind (run row36653Orientation.signs 8 0x846064204286826560846032405154806450)) = box36653_3_gram199_run16 := by decide +kernel

private def box36653_3_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram199_run16.bind (run row36653Orientation.signs 1 0x8460))).map Grid.toRows)
private def box36653_3_gram199_run24 : Option (Grid 11) := box36653_3_gram199_run24Rows.map Grid.ofRows
private theorem box36653_3_gram199_run24_eq : (box36653_3_gram199_run16.bind (run row36653Orientation.signs 1 0x8460)) = box36653_3_gram199_run24 := by decide +kernel

private theorem box36653_3_gram199_run : box36653_3_gram198_left.bind (run row36653Orientation.signs 25 0x84606420428682656084603240515480645082508540654064304230652032106085658254a1405154804380318082508150) = box36653_3_gram199_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x84606420428682656084603240515480645082508540654064304230652032106085658254a1405154804380318082508150 box36653_3_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x84606420428682656084603240515480645082508540654064304230652032106085 box36653_3_gram199_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x846064204286826560846032405154806450 box36653_3_gram199_run16_eq (box36653_3_gram199_run24_eq)))

def box36653_3_gram199 : Tree 11 := .close 25 0x84606420428682656084603240515480645082508540654064304230652032106085658254a1405154804380318082508150
private theorem box36653_3_gram199_checked : box36653_3_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram198_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram199_run (by decide +kernel)

private def box36653_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram198_right.bind (run row36653Orientation.signs 8 0x504240515420426332404286643254a1438042503240428664834051548043808250))).map Grid.toRows)
private def box36653_3_gram200_run0 : Option (Grid 11) := box36653_3_gram200_run0Rows.map Grid.ofRows
private theorem box36653_3_gram200_run0_eq : (box36653_3_gram198_right.bind (run row36653Orientation.signs 8 0x504240515420426332404286643254a1438042503240428664834051548043808250)) = box36653_3_gram200_run0 := by decide +kernel

private def box36653_3_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram200_run0.bind (run row36653Orientation.signs 8 0x504240515420426332404286643254a14380))).map Grid.toRows)
private def box36653_3_gram200_run8 : Option (Grid 11) := box36653_3_gram200_run8Rows.map Grid.ofRows
private theorem box36653_3_gram200_run8_eq : (box36653_3_gram200_run0.bind (run row36653Orientation.signs 8 0x504240515420426332404286643254a14380)) = box36653_3_gram200_run8 := by decide +kernel

private def box36653_3_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram200_run8.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_3_gram200_run16 : Option (Grid 11) := box36653_3_gram200_run16Rows.map Grid.ofRows
private theorem box36653_3_gram200_run16_eq : (box36653_3_gram200_run8.bind (run row36653Orientation.signs 1 0x5042)) = box36653_3_gram200_run16 := by decide +kernel

private theorem box36653_3_gram200_run : box36653_3_gram198_right.bind (run row36653Orientation.signs 17 0x504240515420426332404286643254a1438042503240428664834051548043808250) = box36653_3_gram200_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x504240515420426332404286643254a1438042503240428664834051548043808250 box36653_3_gram200_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504240515420426332404286643254a14380 box36653_3_gram200_run8_eq (box36653_3_gram200_run16_eq))

def box36653_3_gram200 : Tree 11 := .close 17 0x504240515420426332404286643254a1438042503240428664834051548043808250
private theorem box36653_3_gram200_checked : box36653_3_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram198_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram200_run (by decide +kernel)

def box36653_3_gram198 : Tree 11 := .split 15 0xa15454a1a1546032321042514051548031404051548040515480405154a8 0 8 (41571745234831) box36653_3_gram199 box36653_3_gram200
private theorem box36653_3_gram198_checked : box36653_3_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram188_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram198_run box36653_3_gram198_left_eq box36653_3_gram198_right_eq box36653_3_gram199_checked box36653_3_gram200_checked

def box36653_3_gram188 : Tree 11 := .split 1 0x2150 5 8 (-41571745234832) box36653_3_gram189 box36653_3_gram198
private theorem box36653_3_gram188_checked : box36653_3_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram187_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram188_run box36653_3_gram188_left_eq box36653_3_gram188_right_eq box36653_3_gram189_checked box36653_3_gram198_checked

private def box36653_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram187_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_3_gram201_run0 : Option (Grid 11) := box36653_3_gram201_run0Rows.map Grid.ofRows
private theorem box36653_3_gram201_run0_eq : (box36653_3_gram187_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_3_gram201_run0 := by decide +kernel

private theorem box36653_3_gram201_run : box36653_3_gram187_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_3_gram201_run0 :=
  box36653_3_gram201_run0_eq

private def box36653_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram201_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram201_left : Option (Grid 11) := box36653_3_gram201_leftRows.map Grid.ofRows
private theorem box36653_3_gram201_left_eq : splitChild? row36653Orientation.signs box36653_3_gram201_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram201_left := by decide +kernel

private def box36653_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram201_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram201_right : Option (Grid 11) := box36653_3_gram201_rightRows.map Grid.ofRows
private theorem box36653_3_gram201_right_eq : splitChild? row36653Orientation.signs box36653_3_gram201_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram201_right := by decide +kernel

private theorem box36653_3_gram202_run : box36653_3_gram201_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram201_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram201_left

private def box36653_3_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram201_left 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram202_left : Option (Grid 11) := box36653_3_gram202_leftRows.map Grid.ofRows
private theorem box36653_3_gram202_left_eq : splitChild? row36653Orientation.signs box36653_3_gram201_left 0 0 0 8 (41571745234831) false = box36653_3_gram202_left := by decide +kernel

private def box36653_3_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram201_left 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram202_right : Option (Grid 11) := box36653_3_gram202_rightRows.map Grid.ofRows
private theorem box36653_3_gram202_right_eq : splitChild? row36653Orientation.signs box36653_3_gram201_left 0 0 0 8 (41571745234831) true = box36653_3_gram202_right := by decide +kernel

private def box36653_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram202_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram203_run0 : Option (Grid 11) := box36653_3_gram203_run0Rows.map Grid.ofRows
private theorem box36653_3_gram203_run0_eq : (box36653_3_gram202_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram203_run0 := by decide +kernel

private theorem box36653_3_gram203_run : box36653_3_gram202_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram203_run0 :=
  box36653_3_gram203_run0_eq

private def box36653_3_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram203_run0 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram203_left : Option (Grid 11) := box36653_3_gram203_leftRows.map Grid.ofRows
private theorem box36653_3_gram203_left_eq : splitChild? row36653Orientation.signs box36653_3_gram203_run0 0 0 0 5 (170209619367749) false = box36653_3_gram203_left := by decide +kernel

private def box36653_3_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram203_run0 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram203_right : Option (Grid 11) := box36653_3_gram203_rightRows.map Grid.ofRows
private theorem box36653_3_gram203_right_eq : splitChild? row36653Orientation.signs box36653_3_gram203_run0 0 0 0 5 (170209619367749) true = box36653_3_gram203_right := by decide +kernel

private def box36653_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram203_left.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685a0526052405154806520a285608565824051548082502150))).map Grid.toRows)
private def box36653_3_gram204_run0 : Option (Grid 11) := box36653_3_gram204_run0Rows.map Grid.ofRows
private theorem box36653_3_gram204_run0_eq : (box36653_3_gram203_left.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685a0526052405154806520a285608565824051548082502150)) = box36653_3_gram204_run0 := by decide +kernel

private def box36653_3_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram204_run0.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685a052605240515480))).map Grid.toRows)
private def box36653_3_gram204_run8 : Option (Grid 11) := box36653_3_gram204_run8Rows.map Grid.ofRows
private theorem box36653_3_gram204_run8_eq : (box36653_3_gram204_run0.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685a052605240515480)) = box36653_3_gram204_run8 := by decide +kernel

private def box36653_3_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram204_run8.bind (run row36653Orientation.signs 5 0x42104286408660844051))).map Grid.toRows)
private def box36653_3_gram204_run16 : Option (Grid 11) := box36653_3_gram204_run16Rows.map Grid.ofRows
private theorem box36653_3_gram204_run16_eq : (box36653_3_gram204_run8.bind (run row36653Orientation.signs 5 0x42104286408660844051)) = box36653_3_gram204_run16 := by decide +kernel

private theorem box36653_3_gram204_run : box36653_3_gram203_left.bind (run row36653Orientation.signs 21 0x4210428640866084405164a0a6805480a685a0526052405154806520a285608565824051548082502150) = box36653_3_gram204_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4210428640866084405164a0a6805480a685a0526052405154806520a285608565824051548082502150 box36653_3_gram204_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4210428640866084405164a0a6805480a685a052605240515480 box36653_3_gram204_run8_eq (box36653_3_gram204_run16_eq))

def box36653_3_gram204 : Tree 11 := .close 21 0x4210428640866084405164a0a6805480a685a0526052405154806520a285608565824051548082502150
private theorem box36653_3_gram204_checked : box36653_3_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram204_run (by decide +kernel)

private def box36653_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram203_right.bind (run row36653Orientation.signs 6 0xa052a685a285658282502150))).map Grid.toRows)
private def box36653_3_gram205_run0 : Option (Grid 11) := box36653_3_gram205_run0Rows.map Grid.ofRows
private theorem box36653_3_gram205_run0_eq : (box36653_3_gram203_right.bind (run row36653Orientation.signs 6 0xa052a685a285658282502150)) = box36653_3_gram205_run0 := by decide +kernel

private theorem box36653_3_gram205_run : box36653_3_gram203_right.bind (run row36653Orientation.signs 6 0xa052a685a285658282502150) = box36653_3_gram205_run0 :=
  box36653_3_gram205_run0_eq

private def box36653_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram205_run0 0 0 0 8 (15844170408247) false).map Grid.toRows)
private def box36653_3_gram205_left : Option (Grid 11) := box36653_3_gram205_leftRows.map Grid.ofRows
private theorem box36653_3_gram205_left_eq : splitChild? row36653Orientation.signs box36653_3_gram205_run0 0 0 0 8 (15844170408247) false = box36653_3_gram205_left := by decide +kernel

private def box36653_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram205_run0 0 0 0 8 (15844170408247) true).map Grid.toRows)
private def box36653_3_gram205_right : Option (Grid 11) := box36653_3_gram205_rightRows.map Grid.ofRows
private theorem box36653_3_gram205_right_eq : splitChild? row36653Orientation.signs box36653_3_gram205_run0 0 0 0 8 (15844170408247) true = box36653_3_gram205_right := by decide +kernel

private def box36653_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram205_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a08560836052408181508130))).map Grid.toRows)
private def box36653_3_gram206_run0 : Option (Grid 11) := box36653_3_gram206_run0Rows.map Grid.ofRows
private theorem box36653_3_gram206_run0_eq : (box36653_3_gram205_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a08560836052408181508130)) = box36653_3_gram206_run0 := by decide +kernel

private def box36653_3_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram206_run0.bind (run row36653Orientation.signs 6 0x408660846052405164a0a680))).map Grid.toRows)
private def box36653_3_gram206_run8 : Option (Grid 11) := box36653_3_gram206_run8Rows.map Grid.ofRows
private theorem box36653_3_gram206_run8_eq : (box36653_3_gram206_run0.bind (run row36653Orientation.signs 6 0x408660846052405164a0a680)) = box36653_3_gram206_run8 := by decide +kernel

private theorem box36653_3_gram206_run : box36653_3_gram205_left.bind (run row36653Orientation.signs 14 0x408660846052405164a0a68054806520a08560836052408181508130) = box36653_3_gram206_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408660846052405164a0a68054806520a08560836052408181508130 box36653_3_gram206_run0_eq (box36653_3_gram206_run8_eq)

def box36653_3_gram206 : Tree 11 := .close 14 0x408660846052405164a0a68054806520a08560836052408181508130
private theorem box36653_3_gram206_checked : box36653_3_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram206_run (by decide +kernel)

private def box36653_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram205_right.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285a185a083658240815380318082508150))).map Grid.toRows)
private def box36653_3_gram207_run0 : Option (Grid 11) := box36653_3_gram207_run0Rows.map Grid.ofRows
private theorem box36653_3_gram207_run0_eq : (box36653_3_gram205_right.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285a185a083658240815380318082508150)) = box36653_3_gram207_run0 := by decide +kernel

private def box36653_3_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram207_run0.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285))).map Grid.toRows)
private def box36653_3_gram207_run8 : Option (Grid 11) := box36653_3_gram207_run8Rows.map Grid.ofRows
private theorem box36653_3_gram207_run8_eq : (box36653_3_gram207_run0.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285)) = box36653_3_gram207_run8 := by decide +kernel

private def box36653_3_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram207_run8.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480))).map Grid.toRows)
private def box36653_3_gram207_run16 : Option (Grid 11) := box36653_3_gram207_run16Rows.map Grid.ofRows
private theorem box36653_3_gram207_run16_eq : (box36653_3_gram207_run8.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480)) = box36653_3_gram207_run16 := by decide +kernel

private def box36653_3_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram207_run16.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480))).map Grid.toRows)
private def box36653_3_gram207_run24 : Option (Grid 11) := box36653_3_gram207_run24Rows.map Grid.ofRows
private theorem box36653_3_gram207_run24_eq : (box36653_3_gram207_run16.bind (run row36653Orientation.signs 8 0x541040866084546360526432326064306520421042866084645340515480)) = box36653_3_gram207_run24 := by decide +kernel

private def box36653_3_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram207_run24.bind (run row36653Orientation.signs 7 0x5410408660845463605264323260))).map Grid.toRows)
private def box36653_3_gram207_run32 : Option (Grid 11) := box36653_3_gram207_run32Rows.map Grid.ofRows
private theorem box36653_3_gram207_run32_eq : (box36653_3_gram207_run24.bind (run row36653Orientation.signs 7 0x5410408660845463605264323260)) = box36653_3_gram207_run32 := by decide +kernel

private theorem box36653_3_gram207_run : box36653_3_gram205_right.bind (run row36653Orientation.signs 39 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285a185a083658240815380318082508150) = box36653_3_gram207_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285a185a083658240815380318082508150 box36653_3_gram207_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285 box36653_3_gram207_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480 box36653_3_gram207_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x541040866084546360526432326064306520421042866084645340515480 box36653_3_gram207_run24_eq (box36653_3_gram207_run32_eq))))

def box36653_3_gram207 : Tree 11 := .close 39 0x541040866084546360526432326064306520421042866084645340515480438065206084405164a0548040515480a052605254a1405154805310a685a285a185a083658240815380318082508150
private theorem box36653_3_gram207_checked : box36653_3_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram205_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram207_run (by decide +kernel)

def box36653_3_gram205 : Tree 11 := .split 6 0xa052a685a285658282502150 0 8 (15844170408247) box36653_3_gram206 box36653_3_gram207
private theorem box36653_3_gram205_checked : box36653_3_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram203_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram205_run box36653_3_gram205_left_eq box36653_3_gram205_right_eq box36653_3_gram206_checked box36653_3_gram207_checked

def box36653_3_gram203 : Tree 11 := .split 1 0xa083 0 5 (170209619367749) box36653_3_gram204 box36653_3_gram205
private theorem box36653_3_gram203_checked : box36653_3_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram202_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram203_run box36653_3_gram203_left_eq box36653_3_gram203_right_eq box36653_3_gram204_checked box36653_3_gram205_checked

private theorem box36653_3_gram208_run : box36653_3_gram202_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram202_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram202_right

private def box36653_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram202_right 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram208_left : Option (Grid 11) := box36653_3_gram208_leftRows.map Grid.ofRows
private theorem box36653_3_gram208_left_eq : splitChild? row36653Orientation.signs box36653_3_gram202_right 0 0 0 5 (170209619367749) false = box36653_3_gram208_left := by decide +kernel

private def box36653_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram202_right 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram208_right : Option (Grid 11) := box36653_3_gram208_rightRows.map Grid.ofRows
private theorem box36653_3_gram208_right_eq : splitChild? row36653Orientation.signs box36653_3_gram202_right 0 0 0 5 (170209619367749) true = box36653_3_gram208_right := by decide +kernel

private def box36653_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram208_left.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_3_gram209_run0 : Option (Grid 11) := box36653_3_gram209_run0Rows.map Grid.ofRows
private theorem box36653_3_gram209_run0_eq : (box36653_3_gram208_left.bind (run row36653Orientation.signs 1 0x4051)) = box36653_3_gram209_run0 := by decide +kernel

private theorem box36653_3_gram209_run : box36653_3_gram208_left.bind (run row36653Orientation.signs 1 0x4051) = box36653_3_gram209_run0 :=
  box36653_3_gram209_run0_eq

private def box36653_3_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram209_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram209_left : Option (Grid 11) := box36653_3_gram209_leftRows.map Grid.ofRows
private theorem box36653_3_gram209_left_eq : splitChild? row36653Orientation.signs box36653_3_gram209_run0 0 0 0 8 (67299320061414) false = box36653_3_gram209_left := by decide +kernel

private def box36653_3_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram209_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram209_right : Option (Grid 11) := box36653_3_gram209_rightRows.map Grid.ofRows
private theorem box36653_3_gram209_right_eq : splitChild? row36653Orientation.signs box36653_3_gram209_run0 0 0 0 8 (67299320061414) true = box36653_3_gram209_right := by decide +kernel

private def box36653_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram209_left.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310a285a185658240515480318082508150))).map Grid.toRows)
private def box36653_3_gram210_run0 : Option (Grid 11) := box36653_3_gram210_run0Rows.map Grid.ofRows
private theorem box36653_3_gram210_run0_eq : (box36653_3_gram209_left.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310a285a185658240515480318082508150)) = box36653_3_gram210_run0 := by decide +kernel

private def box36653_3_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram210_run0.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310))).map Grid.toRows)
private def box36653_3_gram210_run8 : Option (Grid 11) := box36653_3_gram210_run8Rows.map Grid.ofRows
private theorem box36653_3_gram210_run8_eq : (box36653_3_gram210_run0.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310)) = box36653_3_gram210_run8 := by decide +kernel

private def box36653_3_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram210_run8.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8))).map Grid.toRows)
private def box36653_3_gram210_run16 : Option (Grid 11) := box36653_3_gram210_run16Rows.map Grid.ofRows
private theorem box36653_3_gram210_run16_eq : (box36653_3_gram210_run8.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8)) = box36653_3_gram210_run16 := by decide +kernel

private def box36653_3_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram210_run16.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a8))).map Grid.toRows)
private def box36653_3_gram210_run24 : Option (Grid 11) := box36653_3_gram210_run24Rows.map Grid.ofRows
private theorem box36653_3_gram210_run24_eq : (box36653_3_gram210_run16.bind (run row36653Orientation.signs 8 0x60844063645360526532405132405420421065a853a8)) = box36653_3_gram210_run24 := by decide +kernel

private def box36653_3_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram210_run24.bind (run row36653Orientation.signs 3 0x608440636453))).map Grid.toRows)
private def box36653_3_gram210_run32 : Option (Grid 11) := box36653_3_gram210_run32Rows.map Grid.ofRows
private theorem box36653_3_gram210_run32_eq : (box36653_3_gram210_run24.bind (run row36653Orientation.signs 3 0x608440636453)) = box36653_3_gram210_run32 := by decide +kernel

private theorem box36653_3_gram210_run : box36653_3_gram209_left.bind (run row36653Orientation.signs 35 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310a285a185658240515480318082508150) = box36653_3_gram210_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310a285a185658240515480318082508150 box36653_3_gram210_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310 box36653_3_gram210_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8 box36653_3_gram210_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x60844063645360526532405132405420421065a853a8 box36653_3_gram210_run24_eq (box36653_3_gram210_run32_eq))))

def box36653_3_gram210 : Tree 11 := .close 35 0x60844063645360526532405132405420421065a853a842866453a643405154804380a34053a8a384a05254a140515480538043805310a285a185658240515480318082508150
private theorem box36653_3_gram210_checked : box36653_3_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram210_run (by decide +kernel)

private def box36653_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram209_right.bind (run row36653Orientation.signs 7 0xa083a3844380405154a1a1858150))).map Grid.toRows)
private def box36653_3_gram211_run0 : Option (Grid 11) := box36653_3_gram211_run0Rows.map Grid.ofRows
private theorem box36653_3_gram211_run0_eq : (box36653_3_gram209_right.bind (run row36653Orientation.signs 7 0xa083a3844380405154a1a1858150)) = box36653_3_gram211_run0 := by decide +kernel

private theorem box36653_3_gram211_run : box36653_3_gram209_right.bind (run row36653Orientation.signs 7 0xa083a3844380405154a1a1858150) = box36653_3_gram211_run0 :=
  box36653_3_gram211_run0_eq

private def box36653_3_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram211_run0 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram211_left : Option (Grid 11) := box36653_3_gram211_leftRows.map Grid.ofRows
private theorem box36653_3_gram211_left_eq : splitChild? row36653Orientation.signs box36653_3_gram211_run0 0 0 5 8 (-67299320061416) false = box36653_3_gram211_left := by decide +kernel

private def box36653_3_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram211_run0 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram211_right : Option (Grid 11) := box36653_3_gram211_rightRows.map Grid.ofRows
private theorem box36653_3_gram211_right_eq : splitChild? row36653Orientation.signs box36653_3_gram211_run0 0 0 5 8 (-67299320061416) true = box36653_3_gram211_right := by decide +kernel

private def box36653_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram211_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_3_gram212_run0 : Option (Grid 11) := box36653_3_gram212_run0Rows.map Grid.ofRows
private theorem box36653_3_gram212_run0_eq : (box36653_3_gram211_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_3_gram212_run0 := by decide +kernel

private theorem box36653_3_gram212_run : box36653_3_gram211_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_3_gram212_run0 :=
  box36653_3_gram212_run0_eq

def box36653_3_gram212 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_3_gram212_checked : box36653_3_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram212_run (by decide +kernel)

private def box36653_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram211_right.bind (run row36653Orientation.signs 8 0x6052652065a860a8a085a643a0524380a285405154808250))).map Grid.toRows)
private def box36653_3_gram213_run0 : Option (Grid 11) := box36653_3_gram213_run0Rows.map Grid.ofRows
private theorem box36653_3_gram213_run0_eq : (box36653_3_gram211_right.bind (run row36653Orientation.signs 8 0x6052652065a860a8a085a643a0524380a285405154808250)) = box36653_3_gram213_run0 := by decide +kernel

private def box36653_3_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram213_run0.bind (run row36653Orientation.signs 4 0x6052652065a860a8))).map Grid.toRows)
private def box36653_3_gram213_run8 : Option (Grid 11) := box36653_3_gram213_run8Rows.map Grid.ofRows
private theorem box36653_3_gram213_run8_eq : (box36653_3_gram213_run0.bind (run row36653Orientation.signs 4 0x6052652065a860a8)) = box36653_3_gram213_run8 := by decide +kernel

private theorem box36653_3_gram213_run : box36653_3_gram211_right.bind (run row36653Orientation.signs 12 0x6052652065a860a8a085a643a0524380a285405154808250) = box36653_3_gram213_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x6052652065a860a8a085a643a0524380a285405154808250 box36653_3_gram213_run0_eq (box36653_3_gram213_run8_eq)

def box36653_3_gram213 : Tree 11 := .close 12 0x6052652065a860a8a085a643a0524380a285405154808250
private theorem box36653_3_gram213_checked : box36653_3_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram211_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram213_run (by decide +kernel)

def box36653_3_gram211 : Tree 11 := .split 7 0xa083a3844380405154a1a1858150 5 8 (-67299320061416) box36653_3_gram212 box36653_3_gram213
private theorem box36653_3_gram211_checked : box36653_3_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram209_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram211_run box36653_3_gram211_left_eq box36653_3_gram211_right_eq box36653_3_gram212_checked box36653_3_gram213_checked

def box36653_3_gram209 : Tree 11 := .split 1 0x4051 0 8 (67299320061414) box36653_3_gram210 box36653_3_gram211
private theorem box36653_3_gram209_checked : box36653_3_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram208_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram209_run box36653_3_gram209_left_eq box36653_3_gram209_right_eq box36653_3_gram210_checked box36653_3_gram211_checked

private theorem box36653_3_gram214_run : box36653_3_gram208_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram208_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram208_right

private def box36653_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram208_right 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram214_left : Option (Grid 11) := box36653_3_gram214_leftRows.map Grid.ofRows
private theorem box36653_3_gram214_left_eq : splitChild? row36653Orientation.signs box36653_3_gram208_right 0 0 0 8 (67299320061414) false = box36653_3_gram214_left := by decide +kernel

private def box36653_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram208_right 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram214_right : Option (Grid 11) := box36653_3_gram214_rightRows.map Grid.ofRows
private theorem box36653_3_gram214_right_eq : splitChild? row36653Orientation.signs box36653_3_gram208_right 0 0 0 8 (67299320061414) true = box36653_3_gram214_right := by decide +kernel

private def box36653_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram214_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_3_gram215_run0 : Option (Grid 11) := box36653_3_gram215_run0Rows.map Grid.ofRows
private theorem box36653_3_gram215_run0_eq : (box36653_3_gram214_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_3_gram215_run0 := by decide +kernel

private theorem box36653_3_gram215_run : box36653_3_gram214_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_3_gram215_run0 :=
  box36653_3_gram215_run0_eq

private def box36653_3_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram215_run0 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram215_left : Option (Grid 11) := box36653_3_gram215_leftRows.map Grid.ofRows
private theorem box36653_3_gram215_left_eq : splitChild? row36653Orientation.signs box36653_3_gram215_run0 0 0 5 8 (-67299320061416) false = box36653_3_gram215_left := by decide +kernel

private def box36653_3_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram215_run0 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram215_right : Option (Grid 11) := box36653_3_gram215_rightRows.map Grid.ofRows
private theorem box36653_3_gram215_right_eq : splitChild? row36653Orientation.signs box36653_3_gram215_run0 0 0 5 8 (-67299320061416) true = box36653_3_gram215_right := by decide +kernel

private def box36653_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram215_left.bind (run row36653Orientation.signs 6 0xa05264a8a685a28565828250))).map Grid.toRows)
private def box36653_3_gram216_run0 : Option (Grid 11) := box36653_3_gram216_run0Rows.map Grid.ofRows
private theorem box36653_3_gram216_run0_eq : (box36653_3_gram215_left.bind (run row36653Orientation.signs 6 0xa05264a8a685a28565828250)) = box36653_3_gram216_run0 := by decide +kernel

private theorem box36653_3_gram216_run : box36653_3_gram215_left.bind (run row36653Orientation.signs 6 0xa05264a8a685a28565828250) = box36653_3_gram216_run0 :=
  box36653_3_gram216_run0_eq

private def box36653_3_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram216_run0 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram216_left : Option (Grid 11) := box36653_3_gram216_leftRows.map Grid.ofRows
private theorem box36653_3_gram216_left_eq : splitChild? row36653Orientation.signs box36653_3_gram216_run0 0 0 0 5 (183073406781041) false = box36653_3_gram216_left := by decide +kernel

private def box36653_3_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram216_run0 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram216_right : Option (Grid 11) := box36653_3_gram216_rightRows.map Grid.ofRows
private theorem box36653_3_gram216_right_eq : splitChild? row36653Orientation.signs box36653_3_gram216_run0 0 0 0 5 (183073406781041) true = box36653_3_gram216_right := by decide +kernel

private def box36653_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram216_left.bind (run row36653Orientation.signs 8 0x81648154546364536532613254a14380a18032506120321053a8a085a36561846582408153803180825081502150))).map Grid.toRows)
private def box36653_3_gram217_run0 : Option (Grid 11) := box36653_3_gram217_run0Rows.map Grid.ofRows
private theorem box36653_3_gram217_run0_eq : (box36653_3_gram216_left.bind (run row36653Orientation.signs 8 0x81648154546364536532613254a14380a18032506120321053a8a085a36561846582408153803180825081502150)) = box36653_3_gram217_run0 := by decide +kernel

private def box36653_3_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram217_run0.bind (run row36653Orientation.signs 8 0x81648154546364536532613254a14380a18032506120321053a8a085a365))).map Grid.toRows)
private def box36653_3_gram217_run8 : Option (Grid 11) := box36653_3_gram217_run8Rows.map Grid.ofRows
private theorem box36653_3_gram217_run8_eq : (box36653_3_gram217_run0.bind (run row36653Orientation.signs 8 0x81648154546364536532613254a14380a18032506120321053a8a085a365)) = box36653_3_gram217_run8 := by decide +kernel

private def box36653_3_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram217_run8.bind (run row36653Orientation.signs 7 0x81648154546364536532613254a1))).map Grid.toRows)
private def box36653_3_gram217_run16 : Option (Grid 11) := box36653_3_gram217_run16Rows.map Grid.ofRows
private theorem box36653_3_gram217_run16_eq : (box36653_3_gram217_run8.bind (run row36653Orientation.signs 7 0x81648154546364536532613254a1)) = box36653_3_gram217_run16 := by decide +kernel

private theorem box36653_3_gram217_run : box36653_3_gram216_left.bind (run row36653Orientation.signs 23 0x81648154546364536532613254a14380a18032506120321053a8a085a36561846582408153803180825081502150) = box36653_3_gram217_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x81648154546364536532613254a14380a18032506120321053a8a085a36561846582408153803180825081502150 box36653_3_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x81648154546364536532613254a14380a18032506120321053a8a085a365 box36653_3_gram217_run8_eq (box36653_3_gram217_run16_eq))

def box36653_3_gram217 : Tree 11 := .close 23 0x81648154546364536532613254a14380a18032506120321053a8a085a36561846582408153803180825081502150
private theorem box36653_3_gram217_checked : box36653_3_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram216_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram217_run (by decide +kernel)

private def box36653_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram216_right.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685a085a365658240815380825081502150))).map Grid.toRows)
private def box36653_3_gram218_run0 : Option (Grid 11) := box36653_3_gram218_run0Rows.map Grid.ofRows
private theorem box36653_3_gram218_run0_eq : (box36653_3_gram216_right.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685a085a365658240815380825081502150)) = box36653_3_gram218_run0 := by decide +kernel

private def box36653_3_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram218_run0.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685))).map Grid.toRows)
private def box36653_3_gram218_run8 : Option (Grid 11) := box36653_3_gram218_run8Rows.map Grid.ofRows
private theorem box36653_3_gram218_run8_eq : (box36653_3_gram218_run0.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685)) = box36653_3_gram218_run8 := by decide +kernel

private def box36653_3_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram218_run8.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a083))).map Grid.toRows)
private def box36653_3_gram218_run16 : Option (Grid 11) := box36653_3_gram218_run16Rows.map Grid.ofRows
private theorem box36653_3_gram218_run16_eq : (box36653_3_gram218_run8.bind (run row36653Orientation.signs 8 0x6032326160513260652060a46184a083)) = box36653_3_gram218_run16 := by decide +kernel

private theorem box36653_3_gram218_run : box36653_3_gram216_right.bind (run row36653Orientation.signs 24 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685a085a365658240815380825081502150) = box36653_3_gram218_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685a085a365658240815380825081502150 box36653_3_gram218_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685 box36653_3_gram218_run8_eq (box36653_3_gram218_run16_eq))

def box36653_3_gram218 : Tree 11 := .close 24 0x6032326160513260652060a46184a08364536152605254a14380a18053a8a685a085a365658240815380825081502150
private theorem box36653_3_gram218_checked : box36653_3_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram218_run (by decide +kernel)

def box36653_3_gram216 : Tree 11 := .split 6 0xa05264a8a685a28565828250 0 5 (183073406781041) box36653_3_gram217 box36653_3_gram218
private theorem box36653_3_gram216_checked : box36653_3_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram216_run box36653_3_gram216_left_eq box36653_3_gram216_right_eq box36653_3_gram217_checked box36653_3_gram218_checked

private def box36653_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram215_right.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685a285a185658240515480538082508150))).map Grid.toRows)
private def box36653_3_gram219_run0 : Option (Grid 11) := box36653_3_gram219_run0Rows.map Grid.ofRows
private theorem box36653_3_gram219_run0_eq : (box36653_3_gram215_right.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685a285a185658240515480538082508150)) = box36653_3_gram219_run0 := by decide +kernel

private def box36653_3_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram219_run0.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685))).map Grid.toRows)
private def box36653_3_gram219_run8 : Option (Grid 11) := box36653_3_gram219_run8Rows.map Grid.ofRows
private theorem box36653_3_gram219_run8_eq : (box36653_3_gram219_run0.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685)) = box36653_3_gram219_run8 := by decide +kernel

private def box36653_3_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram219_run8.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a3656084))).map Grid.toRows)
private def box36653_3_gram219_run16 : Option (Grid 11) := box36653_3_gram219_run16Rows.map Grid.ofRows
private theorem box36653_3_gram219_run16_eq : (box36653_3_gram219_run8.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a3656084)) = box36653_3_gram219_run16 := by decide +kernel

private def box36653_3_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram219_run16.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a340))).map Grid.toRows)
private def box36653_3_gram219_run24 : Option (Grid 11) := box36653_3_gram219_run24Rows.map Grid.ofRows
private theorem box36653_3_gram219_run24_eq : (box36653_3_gram219_run16.bind (run row36653Orientation.signs 8 0x408660a4a0836453605240514380a340)) = box36653_3_gram219_run24 := by decide +kernel

private theorem box36653_3_gram219_run : box36653_3_gram215_right.bind (run row36653Orientation.signs 32 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685a285a185658240515480538082508150) = box36653_3_gram219_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685a285a185658240515480538082508150 box36653_3_gram219_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685 box36653_3_gram219_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x408660a4a0836453605240514380a34065205420421053a84286a085a3656084 box36653_3_gram219_run16_eq (box36653_3_gram219_run24_eq)))

def box36653_3_gram219 : Tree 11 := .close 32 0x408660a4a0836453605240514380a34065205420421053a84286a085a36560846453a052605254a1405154804380a685a285a185658240515480538082508150
private theorem box36653_3_gram219_checked : box36653_3_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram215_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram219_run (by decide +kernel)

def box36653_3_gram215 : Tree 11 := .split 3 0x531031808150 5 8 (-67299320061416) box36653_3_gram216 box36653_3_gram219
private theorem box36653_3_gram215_checked : box36653_3_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram214_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram215_run box36653_3_gram215_left_eq box36653_3_gram215_right_eq box36653_3_gram216_checked box36653_3_gram219_checked

private theorem box36653_3_gram220_run : box36653_3_gram214_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram214_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram214_right

private def box36653_3_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram214_right 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram220_left : Option (Grid 11) := box36653_3_gram220_leftRows.map Grid.ofRows
private theorem box36653_3_gram220_left_eq : splitChild? row36653Orientation.signs box36653_3_gram214_right 0 0 5 8 (-67299320061416) false = box36653_3_gram220_left := by decide +kernel

private def box36653_3_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram214_right 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram220_right : Option (Grid 11) := box36653_3_gram220_rightRows.map Grid.ofRows
private theorem box36653_3_gram220_right_eq : splitChild? row36653Orientation.signs box36653_3_gram214_right 0 0 5 8 (-67299320061416) true = box36653_3_gram220_right := by decide +kernel

private theorem box36653_3_gram221_run : box36653_3_gram220_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram220_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram220_left

private def box36653_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram220_left 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram221_left : Option (Grid 11) := box36653_3_gram221_leftRows.map Grid.ofRows
private theorem box36653_3_gram221_left_eq : splitChild? row36653Orientation.signs box36653_3_gram220_left 0 0 0 5 (183073406781041) false = box36653_3_gram221_left := by decide +kernel

private def box36653_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram220_left 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram221_right : Option (Grid 11) := box36653_3_gram221_rightRows.map Grid.ofRows
private theorem box36653_3_gram221_right_eq : splitChild? row36653Orientation.signs box36653_3_gram220_left 0 0 0 5 (183073406781041) true = box36653_3_gram221_right := by decide +kernel

private def box36653_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram221_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_3_gram222_run0 : Option (Grid 11) := box36653_3_gram222_run0Rows.map Grid.ofRows
private theorem box36653_3_gram222_run0_eq : (box36653_3_gram221_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a0524380a285408182508150)) = box36653_3_gram222_run0 := by decide +kernel

private def box36653_3_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram222_run0.bind (run row36653Orientation.signs 3 0x85a080a5a083))).map Grid.toRows)
private def box36653_3_gram222_run8 : Option (Grid 11) := box36653_3_gram222_run8Rows.map Grid.ofRows
private theorem box36653_3_gram222_run8_eq : (box36653_3_gram222_run0.bind (run row36653Orientation.signs 3 0x85a080a5a083)) = box36653_3_gram222_run8 := by decide +kernel

private theorem box36653_3_gram222_run : box36653_3_gram221_left.bind (run row36653Orientation.signs 11 0x85a080a5a083a340a085a0524380a285408182508150) = box36653_3_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x85a080a5a083a340a085a0524380a285408182508150 box36653_3_gram222_run0_eq (box36653_3_gram222_run8_eq)

def box36653_3_gram222 : Tree 11 := .close 11 0x85a080a5a083a340a085a0524380a285408182508150
private theorem box36653_3_gram222_checked : box36653_3_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram222_run (by decide +kernel)

private def box36653_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram221_right.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150))).map Grid.toRows)
private def box36653_3_gram223_run0 : Option (Grid 11) := box36653_3_gram223_run0Rows.map Grid.ofRows
private theorem box36653_3_gram223_run0_eq : (box36653_3_gram221_right.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150)) = box36653_3_gram223_run0 := by decide +kernel

private theorem box36653_3_gram223_run : box36653_3_gram221_right.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150) = box36653_3_gram223_run0 :=
  box36653_3_gram223_run0_eq

private def box36653_3_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram223_run0 0 0 0 8 (80163107474706) false).map Grid.toRows)
private def box36653_3_gram223_left : Option (Grid 11) := box36653_3_gram223_leftRows.map Grid.ofRows
private theorem box36653_3_gram223_left_eq : splitChild? row36653Orientation.signs box36653_3_gram223_run0 0 0 0 8 (80163107474706) false = box36653_3_gram223_left := by decide +kernel

private def box36653_3_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram223_run0 0 0 0 8 (80163107474706) true).map Grid.toRows)
private def box36653_3_gram223_right : Option (Grid 11) := box36653_3_gram223_rightRows.map Grid.ofRows
private theorem box36653_3_gram223_right_eq : splitChild? row36653Orientation.signs box36653_3_gram223_run0 0 0 0 8 (80163107474706) true = box36653_3_gram223_right := by decide +kernel

private def box36653_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram223_left.bind (run row36653Orientation.signs 8 0x43213240428664538253658232614051824142315480438061203210428661845463645365826032408153804380318082508150))).map Grid.toRows)
private def box36653_3_gram224_run0 : Option (Grid 11) := box36653_3_gram224_run0Rows.map Grid.ofRows
private theorem box36653_3_gram224_run0_eq : (box36653_3_gram223_left.bind (run row36653Orientation.signs 8 0x43213240428664538253658232614051824142315480438061203210428661845463645365826032408153804380318082508150)) = box36653_3_gram224_run0 := by decide +kernel

private def box36653_3_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram224_run0.bind (run row36653Orientation.signs 8 0x432132404286645382536582326140518241423154804380612032104286618454636453))).map Grid.toRows)
private def box36653_3_gram224_run8 : Option (Grid 11) := box36653_3_gram224_run8Rows.map Grid.ofRows
private theorem box36653_3_gram224_run8_eq : (box36653_3_gram224_run0.bind (run row36653Orientation.signs 8 0x432132404286645382536582326140518241423154804380612032104286618454636453)) = box36653_3_gram224_run8 := by decide +kernel

private def box36653_3_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram224_run8.bind (run row36653Orientation.signs 8 0x4321324042866453825365823261405182414231))).map Grid.toRows)
private def box36653_3_gram224_run16 : Option (Grid 11) := box36653_3_gram224_run16Rows.map Grid.ofRows
private theorem box36653_3_gram224_run16_eq : (box36653_3_gram224_run8.bind (run row36653Orientation.signs 8 0x4321324042866453825365823261405182414231)) = box36653_3_gram224_run16 := by decide +kernel

private def box36653_3_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram224_run16.bind (run row36653Orientation.signs 2 0x43213240))).map Grid.toRows)
private def box36653_3_gram224_run24 : Option (Grid 11) := box36653_3_gram224_run24Rows.map Grid.ofRows
private theorem box36653_3_gram224_run24_eq : (box36653_3_gram224_run16.bind (run row36653Orientation.signs 2 0x43213240)) = box36653_3_gram224_run24 := by decide +kernel

private theorem box36653_3_gram224_run : box36653_3_gram223_left.bind (run row36653Orientation.signs 26 0x43213240428664538253658232614051824142315480438061203210428661845463645365826032408153804380318082508150) = box36653_3_gram224_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x43213240428664538253658232614051824142315480438061203210428661845463645365826032408153804380318082508150 box36653_3_gram224_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x432132404286645382536582326140518241423154804380612032104286618454636453 box36653_3_gram224_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4321324042866453825365823261405182414231 box36653_3_gram224_run16_eq (box36653_3_gram224_run24_eq)))

def box36653_3_gram224 : Tree 11 := .close 26 0x43213240428664538253658232614051824142315480438061203210428661845463645365826032408153804380318082508150
private theorem box36653_3_gram224_checked : box36653_3_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram223_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram224_run (by decide +kernel)

private def box36653_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram223_right.bind (run row36653Orientation.signs 8 0x4032405132414321428654636453658282414231548043803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_3_gram225_run0 : Option (Grid 11) := box36653_3_gram225_run0Rows.map Grid.ofRows
private theorem box36653_3_gram225_run0_eq : (box36653_3_gram223_right.bind (run row36653Orientation.signs 8 0x4032405132414321428654636453658282414231548043803210428664536582408153804380318082508150)) = box36653_3_gram225_run0 := by decide +kernel

private def box36653_3_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram225_run0.bind (run row36653Orientation.signs 8 0x40324051324143214286546364536582824142315480438032104286))).map Grid.toRows)
private def box36653_3_gram225_run8 : Option (Grid 11) := box36653_3_gram225_run8Rows.map Grid.ofRows
private theorem box36653_3_gram225_run8_eq : (box36653_3_gram225_run0.bind (run row36653Orientation.signs 8 0x40324051324143214286546364536582824142315480438032104286)) = box36653_3_gram225_run8 := by decide +kernel

private def box36653_3_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram225_run8.bind (run row36653Orientation.signs 6 0x403240513241432142865463))).map Grid.toRows)
private def box36653_3_gram225_run16 : Option (Grid 11) := box36653_3_gram225_run16Rows.map Grid.ofRows
private theorem box36653_3_gram225_run16_eq : (box36653_3_gram225_run8.bind (run row36653Orientation.signs 6 0x403240513241432142865463)) = box36653_3_gram225_run16 := by decide +kernel

private theorem box36653_3_gram225_run : box36653_3_gram223_right.bind (run row36653Orientation.signs 22 0x4032405132414321428654636453658282414231548043803210428664536582408153804380318082508150) = box36653_3_gram225_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4032405132414321428654636453658282414231548043803210428664536582408153804380318082508150 box36653_3_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40324051324143214286546364536582824142315480438032104286 box36653_3_gram225_run8_eq (box36653_3_gram225_run16_eq))

def box36653_3_gram225 : Tree 11 := .close 22 0x4032405132414321428654636453658282414231548043803210428664536582408153804380318082508150
private theorem box36653_3_gram225_checked : box36653_3_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram223_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram225_run (by decide +kernel)

def box36653_3_gram223 : Tree 11 := .split 8 0x4210405154a15310a185318081502150 0 8 (80163107474706) box36653_3_gram224 box36653_3_gram225
private theorem box36653_3_gram223_checked : box36653_3_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram221_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram223_run box36653_3_gram223_left_eq box36653_3_gram223_right_eq box36653_3_gram224_checked box36653_3_gram225_checked

def box36653_3_gram221 : Tree 11 := .split 0 0x0 0 5 (183073406781041) box36653_3_gram222 box36653_3_gram223
private theorem box36653_3_gram221_checked : box36653_3_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram220_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram221_run box36653_3_gram221_left_eq box36653_3_gram221_right_eq box36653_3_gram222_checked box36653_3_gram223_checked

private def box36653_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram220_right.bind (run row36653Orientation.signs 6 0x4380a2854081318082508150))).map Grid.toRows)
private def box36653_3_gram226_run0 : Option (Grid 11) := box36653_3_gram226_run0Rows.map Grid.ofRows
private theorem box36653_3_gram226_run0_eq : (box36653_3_gram220_right.bind (run row36653Orientation.signs 6 0x4380a2854081318082508150)) = box36653_3_gram226_run0 := by decide +kernel

private theorem box36653_3_gram226_run : box36653_3_gram220_right.bind (run row36653Orientation.signs 6 0x4380a2854081318082508150) = box36653_3_gram226_run0 :=
  box36653_3_gram226_run0_eq

private def box36653_3_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram226_run0 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram226_left : Option (Grid 11) := box36653_3_gram226_leftRows.map Grid.ofRows
private theorem box36653_3_gram226_left_eq : splitChild? row36653Orientation.signs box36653_3_gram226_run0 0 0 0 5 (183073406781041) false = box36653_3_gram226_left := by decide +kernel

private def box36653_3_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram226_run0 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram226_right : Option (Grid 11) := box36653_3_gram226_rightRows.map Grid.ofRows
private theorem box36653_3_gram226_right_eq : splitChild? row36653Orientation.signs box36653_3_gram226_run0 0 0 0 5 (183073406781041) true = box36653_3_gram226_right := by decide +kernel

private def box36653_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram226_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480))).map Grid.toRows)
private def box36653_3_gram227_run0 : Option (Grid 11) := box36653_3_gram227_run0Rows.map Grid.ofRows
private theorem box36653_3_gram227_run0_eq : (box36653_3_gram226_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480)) = box36653_3_gram227_run0 := by decide +kernel

private theorem box36653_3_gram227_run : box36653_3_gram226_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480) = box36653_3_gram227_run0 :=
  box36653_3_gram227_run0_eq

def box36653_3_gram227 : Tree 11 := .close 7 0x80a5a083a340a085a05240515480
private theorem box36653_3_gram227_checked : box36653_3_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram227_run (by decide +kernel)

private def box36653_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram226_right.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a18565824081538031808250815021505310))).map Grid.toRows)
private def box36653_3_gram228_run0 : Option (Grid 11) := box36653_3_gram228_run0Rows.map Grid.ofRows
private theorem box36653_3_gram228_run0_eq : (box36653_3_gram226_right.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a18565824081538031808250815021505310)) = box36653_3_gram228_run0 := by decide +kernel

private def box36653_3_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram228_run0.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a185))).map Grid.toRows)
private def box36653_3_gram228_run8 : Option (Grid 11) := box36653_3_gram228_run8Rows.map Grid.ofRows
private theorem box36653_3_gram228_run8_eq : (box36653_3_gram228_run0.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a185)) = box36653_3_gram228_run8 := by decide +kernel

private def box36653_3_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram228_run8.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a3846184))).map Grid.toRows)
private def box36653_3_gram228_run16 : Option (Grid 11) := box36653_3_gram228_run16Rows.map Grid.ofRows
private theorem box36653_3_gram228_run16_eq : (box36653_3_gram228_run8.bind (run row36653Orientation.signs 8 0x4321438032404230312042866453825332614051612053a8a3846184)) = box36653_3_gram228_run16 := by decide +kernel

private def box36653_3_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram228_run16.bind (run row36653Orientation.signs 6 0x432143803240423031204286))).map Grid.toRows)
private def box36653_3_gram228_run24 : Option (Grid 11) := box36653_3_gram228_run24Rows.map Grid.ofRows
private theorem box36653_3_gram228_run24_eq : (box36653_3_gram228_run16.bind (run row36653Orientation.signs 6 0x432143803240423031204286)) = box36653_3_gram228_run24 := by decide +kernel

private theorem box36653_3_gram228_run : box36653_3_gram226_right.bind (run row36653Orientation.signs 30 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a18565824081538031808250815021505310) = box36653_3_gram228_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a18565824081538031808250815021505310 box36653_3_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a185 box36653_3_gram228_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x4321438032404230312042866453825332614051612053a8a3846184 box36653_3_gram228_run16_eq (box36653_3_gram228_run24_eq)))

def box36653_3_gram228 : Tree 11 := .close 30 0x4321438032404230312042866453825332614051612053a8a384618454636453605254a1438053103210a18565824081538031808250815021505310
private theorem box36653_3_gram228_checked : box36653_3_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram228_run (by decide +kernel)

def box36653_3_gram226 : Tree 11 := .split 6 0x4380a2854081318082508150 0 5 (183073406781041) box36653_3_gram227 box36653_3_gram228
private theorem box36653_3_gram226_checked : box36653_3_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram220_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram226_run box36653_3_gram226_left_eq box36653_3_gram226_right_eq box36653_3_gram227_checked box36653_3_gram228_checked

def box36653_3_gram220 : Tree 11 := .split 0 0x0 5 8 (-67299320061416) box36653_3_gram221 box36653_3_gram226
private theorem box36653_3_gram220_checked : box36653_3_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram220_run box36653_3_gram220_left_eq box36653_3_gram220_right_eq box36653_3_gram221_checked box36653_3_gram226_checked

def box36653_3_gram214 : Tree 11 := .split 0 0x0 0 8 (67299320061414) box36653_3_gram215 box36653_3_gram220
private theorem box36653_3_gram214_checked : box36653_3_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram208_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram214_run box36653_3_gram214_left_eq box36653_3_gram214_right_eq box36653_3_gram215_checked box36653_3_gram220_checked

def box36653_3_gram208 : Tree 11 := .split 0 0x0 0 5 (170209619367749) box36653_3_gram209 box36653_3_gram214
private theorem box36653_3_gram208_checked : box36653_3_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram202_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram208_run box36653_3_gram208_left_eq box36653_3_gram208_right_eq box36653_3_gram209_checked box36653_3_gram214_checked

def box36653_3_gram202 : Tree 11 := .split 0 0x0 0 8 (41571745234831) box36653_3_gram203 box36653_3_gram208
private theorem box36653_3_gram202_checked : box36653_3_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram201_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram202_run box36653_3_gram202_left_eq box36653_3_gram202_right_eq box36653_3_gram203_checked box36653_3_gram208_checked

private def box36653_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram201_right.bind (run row36653Orientation.signs 2 0x405154a8))).map Grid.toRows)
private def box36653_3_gram229_run0 : Option (Grid 11) := box36653_3_gram229_run0Rows.map Grid.ofRows
private theorem box36653_3_gram229_run0_eq : (box36653_3_gram201_right.bind (run row36653Orientation.signs 2 0x405154a8)) = box36653_3_gram229_run0 := by decide +kernel

private theorem box36653_3_gram229_run : box36653_3_gram201_right.bind (run row36653Orientation.signs 2 0x405154a8) = box36653_3_gram229_run0 :=
  box36653_3_gram229_run0_eq

private def box36653_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram229_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram229_left : Option (Grid 11) := box36653_3_gram229_leftRows.map Grid.ofRows
private theorem box36653_3_gram229_left_eq : splitChild? row36653Orientation.signs box36653_3_gram229_run0 0 0 0 8 (41571745234831) false = box36653_3_gram229_left := by decide +kernel

private def box36653_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram229_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram229_right : Option (Grid 11) := box36653_3_gram229_rightRows.map Grid.ofRows
private theorem box36653_3_gram229_right_eq : splitChild? row36653Orientation.signs box36653_3_gram229_run0 0 0 0 8 (41571745234831) true = box36653_3_gram229_right := by decide +kernel

private def box36653_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram229_left.bind (run row36653Orientation.signs 8 0x64806420421042866084405154806430541060524051548043806582405154808250))).map Grid.toRows)
private def box36653_3_gram230_run0 : Option (Grid 11) := box36653_3_gram230_run0Rows.map Grid.ofRows
private theorem box36653_3_gram230_run0_eq : (box36653_3_gram229_left.bind (run row36653Orientation.signs 8 0x64806420421042866084405154806430541060524051548043806582405154808250)) = box36653_3_gram230_run0 := by decide +kernel

private def box36653_3_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram230_run0.bind (run row36653Orientation.signs 8 0x648064204210428660844051548064305410))).map Grid.toRows)
private def box36653_3_gram230_run8 : Option (Grid 11) := box36653_3_gram230_run8Rows.map Grid.ofRows
private theorem box36653_3_gram230_run8_eq : (box36653_3_gram230_run0.bind (run row36653Orientation.signs 8 0x648064204210428660844051548064305410)) = box36653_3_gram230_run8 := by decide +kernel

private def box36653_3_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram230_run8.bind (run row36653Orientation.signs 1 0x6480))).map Grid.toRows)
private def box36653_3_gram230_run16 : Option (Grid 11) := box36653_3_gram230_run16Rows.map Grid.ofRows
private theorem box36653_3_gram230_run16_eq : (box36653_3_gram230_run8.bind (run row36653Orientation.signs 1 0x6480)) = box36653_3_gram230_run16 := by decide +kernel

private theorem box36653_3_gram230_run : box36653_3_gram229_left.bind (run row36653Orientation.signs 17 0x64806420421042866084405154806430541060524051548043806582405154808250) = box36653_3_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x64806420421042866084405154806430541060524051548043806582405154808250 box36653_3_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x648064204210428660844051548064305410 box36653_3_gram230_run8_eq (box36653_3_gram230_run16_eq))

def box36653_3_gram230 : Tree 11 := .close 17 0x64806420421042866084405154806430541060524051548043806582405154808250
private theorem box36653_3_gram230_checked : box36653_3_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram229_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram230_run (by decide +kernel)

private def box36653_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram229_right.bind (run row36653Orientation.signs 8 0xa083604340514380a340a052605254a1405154804380a285a18565824051548082508150))).map Grid.toRows)
private def box36653_3_gram231_run0 : Option (Grid 11) := box36653_3_gram231_run0Rows.map Grid.ofRows
private theorem box36653_3_gram231_run0_eq : (box36653_3_gram229_right.bind (run row36653Orientation.signs 8 0xa083604340514380a340a052605254a1405154804380a285a18565824051548082508150)) = box36653_3_gram231_run0 := by decide +kernel

private def box36653_3_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram231_run0.bind (run row36653Orientation.signs 8 0xa083604340514380a340a052605254a140515480))).map Grid.toRows)
private def box36653_3_gram231_run8 : Option (Grid 11) := box36653_3_gram231_run8Rows.map Grid.ofRows
private theorem box36653_3_gram231_run8_eq : (box36653_3_gram231_run0.bind (run row36653Orientation.signs 8 0xa083604340514380a340a052605254a140515480)) = box36653_3_gram231_run8 := by decide +kernel

private def box36653_3_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram231_run8.bind (run row36653Orientation.signs 2 0xa0836043))).map Grid.toRows)
private def box36653_3_gram231_run16 : Option (Grid 11) := box36653_3_gram231_run16Rows.map Grid.ofRows
private theorem box36653_3_gram231_run16_eq : (box36653_3_gram231_run8.bind (run row36653Orientation.signs 2 0xa0836043)) = box36653_3_gram231_run16 := by decide +kernel

private theorem box36653_3_gram231_run : box36653_3_gram229_right.bind (run row36653Orientation.signs 18 0xa083604340514380a340a052605254a1405154804380a285a18565824051548082508150) = box36653_3_gram231_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa083604340514380a340a052605254a1405154804380a285a18565824051548082508150 box36653_3_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa083604340514380a340a052605254a140515480 box36653_3_gram231_run8_eq (box36653_3_gram231_run16_eq))

private def box36653_3_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram231_run16 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram231_left : Option (Grid 11) := box36653_3_gram231_leftRows.map Grid.ofRows
private theorem box36653_3_gram231_left_eq : splitChild? row36653Orientation.signs box36653_3_gram231_run16 0 0 0 5 (170209619367749) false = box36653_3_gram231_left := by decide +kernel

private def box36653_3_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram231_run16 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram231_right : Option (Grid 11) := box36653_3_gram231_rightRows.map Grid.ofRows
private theorem box36653_3_gram231_right_eq : splitChild? row36653Orientation.signs box36653_3_gram231_run16 0 0 0 5 (170209619367749) true = box36653_3_gram231_right := by decide +kernel

private def box36653_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram231_left.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286826561846043605243806430652060436052405154808250815021506520))).map Grid.toRows)
private def box36653_3_gram232_run0 : Option (Grid 11) := box36653_3_gram232_run0Rows.map Grid.ofRows
private theorem box36653_3_gram232_run0_eq : (box36653_3_gram231_left.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286826561846043605243806430652060436052405154808250815021506520)) = box36653_3_gram232_run0 := by decide +kernel

private def box36653_3_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram232_run0.bind (run row36653Orientation.signs 8 0x604260514051652054206120421042868265618460436052438064306520))).map Grid.toRows)
private def box36653_3_gram232_run8 : Option (Grid 11) := box36653_3_gram232_run8Rows.map Grid.ofRows
private theorem box36653_3_gram232_run8_eq : (box36653_3_gram232_run0.bind (run row36653Orientation.signs 8 0x604260514051652054206120421042868265618460436052438064306520)) = box36653_3_gram232_run8 := by decide +kernel

private def box36653_3_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram232_run8.bind (run row36653Orientation.signs 7 0x6042605140516520542061204210))).map Grid.toRows)
private def box36653_3_gram232_run16 : Option (Grid 11) := box36653_3_gram232_run16Rows.map Grid.ofRows
private theorem box36653_3_gram232_run16_eq : (box36653_3_gram232_run8.bind (run row36653Orientation.signs 7 0x6042605140516520542061204210)) = box36653_3_gram232_run16 := by decide +kernel

private theorem box36653_3_gram232_run : box36653_3_gram231_left.bind (run row36653Orientation.signs 23 0x60426051405165205420612042104286826561846043605243806430652060436052405154808250815021506520) = box36653_3_gram232_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x60426051405165205420612042104286826561846043605243806430652060436052405154808250815021506520 box36653_3_gram232_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x604260514051652054206120421042868265618460436052438064306520 box36653_3_gram232_run8_eq (box36653_3_gram232_run16_eq))

def box36653_3_gram232 : Tree 11 := .close 23 0x60426051405165205420612042104286826561846043605243806430652060436052405154808250815021506520
private theorem box36653_3_gram232_checked : box36653_3_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram231_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram232_run (by decide +kernel)

private def box36653_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram231_right.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210a285a185605231808250815021506520))).map Grid.toRows)
private def box36653_3_gram233_run0 : Option (Grid 11) := box36653_3_gram233_run0Rows.map Grid.ofRows
private theorem box36653_3_gram233_run0_eq : (box36653_3_gram231_right.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210a285a185605231808250815021506520)) = box36653_3_gram233_run0 := by decide +kernel

private def box36653_3_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram233_run0.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210))).map Grid.toRows)
private def box36653_3_gram233_run8 : Option (Grid 11) := box36653_3_gram233_run8Rows.map Grid.ofRows
private theorem box36653_3_gram233_run8_eq : (box36653_3_gram233_run0.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210)) = box36653_3_gram233_run8 := by decide +kernel

private def box36653_3_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram233_run8.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051))).map Grid.toRows)
private def box36653_3_gram233_run16 : Option (Grid 11) := box36653_3_gram233_run16Rows.map Grid.ofRows
private theorem box36653_3_gram233_run16_eq : (box36653_3_gram233_run8.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051)) = box36653_3_gram233_run16 := by decide +kernel

private def box36653_3_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram233_run16.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286))).map Grid.toRows)
private def box36653_3_gram233_run24 : Option (Grid 11) := box36653_3_gram233_run24Rows.map Grid.ofRows
private theorem box36653_3_gram233_run24_eq : (box36653_3_gram233_run16.bind (run row36653Orientation.signs 8 0x43623261432132406130421061844263316260526532643240513240542061204286)) = box36653_3_gram233_run24 := by decide +kernel

private def box36653_3_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram233_run24.bind (run row36653Orientation.signs 8 0x436232614321324061304210618442633162))).map Grid.toRows)
private def box36653_3_gram233_run32 : Option (Grid 11) := box36653_3_gram233_run32Rows.map Grid.ofRows
private theorem box36653_3_gram233_run32_eq : (box36653_3_gram233_run24.bind (run row36653Orientation.signs 8 0x436232614321324061304210618442633162)) = box36653_3_gram233_run32 := by decide +kernel

private def box36653_3_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram233_run32.bind (run row36653Orientation.signs 1 0x4362))).map Grid.toRows)
private def box36653_3_gram233_run40 : Option (Grid 11) := box36653_3_gram233_run40Rows.map Grid.ofRows
private theorem box36653_3_gram233_run40_eq : (box36653_3_gram233_run32.bind (run row36653Orientation.signs 1 0x4362)) = box36653_3_gram233_run40 := by decide +kernel

private theorem box36653_3_gram233_run : box36653_3_gram231_right.bind (run row36653Orientation.signs 41 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210a285a185605231808250815021506520) = box36653_3_gram233_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210a285a185605231808250815021506520 box36653_3_gram233_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210 box36653_3_gram233_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051 box36653_3_gram233_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x43623261432132406130421061844263316260526532643240513240542061204286 box36653_3_gram233_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x436232614321324061304210618442633162 box36653_3_gram233_run32_eq (box36653_3_gram233_run40_eq)))))

def box36653_3_gram233 : Tree 11 := .close 41 0x43623261432132406130421061844263316260526532643240513240542061204286618464a043803260a083604360524051a3406520a052605254a1652053104210a285a185605231808250815021506520
private theorem box36653_3_gram233_checked : box36653_3_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram231_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram233_run (by decide +kernel)

def box36653_3_gram231 : Tree 11 := .split 18 0xa083604340514380a340a052605254a1405154804380a285a18565824051548082508150 0 5 (170209619367749) box36653_3_gram232 box36653_3_gram233
private theorem box36653_3_gram231_checked : box36653_3_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram231_run box36653_3_gram231_left_eq box36653_3_gram231_right_eq box36653_3_gram232_checked box36653_3_gram233_checked

def box36653_3_gram229 : Tree 11 := .split 2 0x405154a8 0 8 (41571745234831) box36653_3_gram230 box36653_3_gram231
private theorem box36653_3_gram229_checked : box36653_3_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram229_run box36653_3_gram229_left_eq box36653_3_gram229_right_eq box36653_3_gram230_checked box36653_3_gram231_checked

def box36653_3_gram201 : Tree 11 := .split 2 0x40512150 5 8 (-41571745234832) box36653_3_gram202 box36653_3_gram229
private theorem box36653_3_gram201_checked : box36653_3_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram187_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram201_run box36653_3_gram201_left_eq box36653_3_gram201_right_eq box36653_3_gram202_checked box36653_3_gram229_checked

def box36653_3_gram187 : Tree 11 := .split 0 0x0 0 5 (144482044541165) box36653_3_gram188 box36653_3_gram201
theorem box36653_3_gram187_checked : box36653_3_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram187_run box36653_3_gram187_left_eq box36653_3_gram187_right_eq box36653_3_gram188_checked box36653_3_gram201_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

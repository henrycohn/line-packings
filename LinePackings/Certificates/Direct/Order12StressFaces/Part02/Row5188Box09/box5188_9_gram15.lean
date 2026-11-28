module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.Bounds

/-! # Gram checks for row 5188 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_9_gram15_run : box5188_9_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_9_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_9_gram1_right

private def box5188_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram1_right 0 0 2 9 (69094882116933) false).map Grid.toRows)
private def box5188_9_gram15_left : Option (Grid 12) := box5188_9_gram15_leftRows.map Grid.ofRows
private theorem box5188_9_gram15_left_eq : splitChild? row5188Orientation.signs box5188_9_gram1_right 0 0 2 9 (69094882116933) false = box5188_9_gram15_left := by decide +kernel

private def box5188_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram1_right 0 0 2 9 (69094882116933) true).map Grid.toRows)
private def box5188_9_gram15_right : Option (Grid 12) := box5188_9_gram15_rightRows.map Grid.ofRows
private theorem box5188_9_gram15_right_eq : splitChild? row5188Orientation.signs box5188_9_gram1_right 0 0 2 9 (69094882116933) true = box5188_9_gram15_right := by decide +kernel

private theorem box5188_9_gram16_run : box5188_9_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_9_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_9_gram15_left

private def box5188_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram15_left 0 0 3 9 (-66759718622996) false).map Grid.toRows)
private def box5188_9_gram16_left : Option (Grid 12) := box5188_9_gram16_leftRows.map Grid.ofRows
private theorem box5188_9_gram16_left_eq : splitChild? row5188Orientation.signs box5188_9_gram15_left 0 0 3 9 (-66759718622996) false = box5188_9_gram16_left := by decide +kernel

private def box5188_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram15_left 0 0 3 9 (-66759718622996) true).map Grid.toRows)
private def box5188_9_gram16_right : Option (Grid 12) := box5188_9_gram16_rightRows.map Grid.ofRows
private theorem box5188_9_gram16_right_eq : splitChild? row5188Orientation.signs box5188_9_gram15_left 0 0 3 9 (-66759718622996) true = box5188_9_gram16_right := by decide +kernel

private def box5188_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_9_gram17_run0 : Option (Grid 12) := box5188_9_gram17_run0Rows.map Grid.ofRows
private theorem box5188_9_gram17_run0_eq : (box5188_9_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_9_gram17_run0 := by decide +kernel

private theorem box5188_9_gram17_run : box5188_9_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_9_gram17_run0 :=
  box5188_9_gram17_run0_eq

private def box5188_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram17_run0 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram17_left : Option (Grid 12) := box5188_9_gram17_leftRows.map Grid.ofRows
private theorem box5188_9_gram17_left_eq : splitChild? row5188Orientation.signs box5188_9_gram17_run0 0 0 2 3 (83508573200288) false = box5188_9_gram17_left := by decide +kernel

private def box5188_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram17_run0 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram17_right : Option (Grid 12) := box5188_9_gram17_rightRows.map Grid.ofRows
private theorem box5188_9_gram17_right_eq : splitChild? row5188Orientation.signs box5188_9_gram17_run0 0 0 2 3 (83508573200288) true = box5188_9_gram17_right := by decide +kernel

private def box5188_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram17_left.bind (run row5188Orientation.signs 8 0x536251205062652121305120519250629132326165216130213051205062603232616521613021306032326161302130512051925062913260323261613021636032326172302130))).map Grid.toRows)
private def box5188_9_gram18_run0 : Option (Grid 12) := box5188_9_gram18_run0Rows.map Grid.ofRows
private theorem box5188_9_gram18_run0_eq : (box5188_9_gram17_left.bind (run row5188Orientation.signs 8 0x536251205062652121305120519250629132326165216130213051205062603232616521613021306032326161302130512051925062913260323261613021636032326172302130)) = box5188_9_gram18_run0 := by decide +kernel

private def box5188_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_run0.bind (run row5188Orientation.signs 8 0x5362512050626521213051205192506291323261652161302130512050626032326165216130213060323261613021305120519250629132))).map Grid.toRows)
private def box5188_9_gram18_run8 : Option (Grid 12) := box5188_9_gram18_run8Rows.map Grid.ofRows
private theorem box5188_9_gram18_run8_eq : (box5188_9_gram18_run0.bind (run row5188Orientation.signs 8 0x5362512050626521213051205192506291323261652161302130512050626032326165216130213060323261613021305120519250629132)) = box5188_9_gram18_run8 := by decide +kernel

private def box5188_9_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_run8.bind (run row5188Orientation.signs 8 0x53625120506265212130512051925062913232616521613021305120506260323261652161302130))).map Grid.toRows)
private def box5188_9_gram18_run16 : Option (Grid 12) := box5188_9_gram18_run16Rows.map Grid.ofRows
private theorem box5188_9_gram18_run16_eq : (box5188_9_gram18_run8.bind (run row5188Orientation.signs 8 0x53625120506265212130512051925062913232616521613021305120506260323261652161302130)) = box5188_9_gram18_run16 := by decide +kernel

private def box5188_9_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_run16.bind (run row5188Orientation.signs 8 0x536251205062652121305120519250629132326165216130))).map Grid.toRows)
private def box5188_9_gram18_run24 : Option (Grid 12) := box5188_9_gram18_run24Rows.map Grid.ofRows
private theorem box5188_9_gram18_run24_eq : (box5188_9_gram18_run16.bind (run row5188Orientation.signs 8 0x536251205062652121305120519250629132326165216130)) = box5188_9_gram18_run24 := by decide +kernel

private def box5188_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_run24.bind (run row5188Orientation.signs 4 0x5362512050626521))).map Grid.toRows)
private def box5188_9_gram18_run32 : Option (Grid 12) := box5188_9_gram18_run32Rows.map Grid.ofRows
private theorem box5188_9_gram18_run32_eq : (box5188_9_gram18_run24.bind (run row5188Orientation.signs 4 0x5362512050626521)) = box5188_9_gram18_run32 := by decide +kernel

private theorem box5188_9_gram18_run : box5188_9_gram17_left.bind (run row5188Orientation.signs 36 0x536251205062652121305120519250629132326165216130213051205062603232616521613021306032326161302130512051925062913260323261613021636032326172302130) = box5188_9_gram18_run32 :=
  run_from_eq row5188Orientation.signs 8 28 0x536251205062652121305120519250629132326165216130213051205062603232616521613021306032326161302130512051925062913260323261613021636032326172302130 box5188_9_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 20 0x5362512050626521213051205192506291323261652161302130512050626032326165216130213060323261613021305120519250629132 box5188_9_gram18_run8_eq (run_from_eq row5188Orientation.signs 8 12 0x53625120506265212130512051925062913232616521613021305120506260323261652161302130 box5188_9_gram18_run16_eq (run_from_eq row5188Orientation.signs 8 4 0x536251205062652121305120519250629132326165216130 box5188_9_gram18_run24_eq (box5188_9_gram18_run32_eq))))

private def box5188_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram18_run32 0 0 2 9 (46206144489423) false).map Grid.toRows)
private def box5188_9_gram18_left : Option (Grid 12) := box5188_9_gram18_leftRows.map Grid.ofRows
private theorem box5188_9_gram18_left_eq : splitChild? row5188Orientation.signs box5188_9_gram18_run32 0 0 2 9 (46206144489423) false = box5188_9_gram18_left := by decide +kernel

private def box5188_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram18_run32 0 0 2 9 (46206144489423) true).map Grid.toRows)
private def box5188_9_gram18_right : Option (Grid 12) := box5188_9_gram18_rightRows.map Grid.ofRows
private theorem box5188_9_gram18_right_eq : splitChild? row5188Orientation.signs box5188_9_gram18_run32 0 0 2 9 (46206144489423) true = box5188_9_gram18_right := by decide +kernel

private def box5188_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_left.bind (run row5188Orientation.signs 8 0x321021636152513253977521729572935192))).map Grid.toRows)
private def box5188_9_gram19_run0 : Option (Grid 12) := box5188_9_gram19_run0Rows.map Grid.ofRows
private theorem box5188_9_gram19_run0_eq : (box5188_9_gram18_left.bind (run row5188Orientation.signs 8 0x321021636152513253977521729572935192)) = box5188_9_gram19_run0 := by decide +kernel

private def box5188_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram19_run0.bind (run row5188Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5188_9_gram19_run8 : Option (Grid 12) := box5188_9_gram19_run8Rows.map Grid.ofRows
private theorem box5188_9_gram19_run8_eq : (box5188_9_gram19_run0.bind (run row5188Orientation.signs 1 0x3210)) = box5188_9_gram19_run8 := by decide +kernel

private theorem box5188_9_gram19_run : box5188_9_gram18_left.bind (run row5188Orientation.signs 9 0x321021636152513253977521729572935192) = box5188_9_gram19_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x321021636152513253977521729572935192 box5188_9_gram19_run0_eq (box5188_9_gram19_run8_eq)

def box5188_9_gram19 : Tree 12 := .close 9 0x321021636152513253977521729572935192
private theorem box5188_9_gram19_checked : box5188_9_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram19_run (by decide +kernel)

private def box5188_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram18_right.bind (run row5188Orientation.signs 8 0x3297729572937263762175213297729575215192713251327295769351635392519291329621))).map Grid.toRows)
private def box5188_9_gram20_run0 : Option (Grid 12) := box5188_9_gram20_run0Rows.map Grid.ofRows
private theorem box5188_9_gram20_run0_eq : (box5188_9_gram18_right.bind (run row5188Orientation.signs 8 0x3297729572937263762175213297729575215192713251327295769351635392519291329621)) = box5188_9_gram20_run0 := by decide +kernel

private def box5188_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram20_run0.bind (run row5188Orientation.signs 8 0x32977295729372637621752132977295752151927132))).map Grid.toRows)
private def box5188_9_gram20_run8 : Option (Grid 12) := box5188_9_gram20_run8Rows.map Grid.ofRows
private theorem box5188_9_gram20_run8_eq : (box5188_9_gram20_run0.bind (run row5188Orientation.signs 8 0x32977295729372637621752132977295752151927132)) = box5188_9_gram20_run8 := by decide +kernel

private def box5188_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram20_run8.bind (run row5188Orientation.signs 3 0x329772957293))).map Grid.toRows)
private def box5188_9_gram20_run16 : Option (Grid 12) := box5188_9_gram20_run16Rows.map Grid.ofRows
private theorem box5188_9_gram20_run16_eq : (box5188_9_gram20_run8.bind (run row5188Orientation.signs 3 0x329772957293)) = box5188_9_gram20_run16 := by decide +kernel

private theorem box5188_9_gram20_run : box5188_9_gram18_right.bind (run row5188Orientation.signs 19 0x3297729572937263762175213297729575215192713251327295769351635392519291329621) = box5188_9_gram20_run16 :=
  run_from_eq row5188Orientation.signs 8 11 0x3297729572937263762175213297729575215192713251327295769351635392519291329621 box5188_9_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 3 0x32977295729372637621752132977295752151927132 box5188_9_gram20_run8_eq (box5188_9_gram20_run16_eq))

def box5188_9_gram20 : Tree 12 := .close 19 0x3297729572937263762175213297729575215192713251327295769351635392519291329621
private theorem box5188_9_gram20_checked : box5188_9_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram20_run (by decide +kernel)

def box5188_9_gram18 : Tree 12 := .split 36 0x536251205062652121305120519250629132326165216130213051205062603232616521613021306032326161302130512051925062913260323261613021636032326172302130 2 9 (46206144489423) box5188_9_gram19 box5188_9_gram20
private theorem box5188_9_gram18_checked : box5188_9_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram18_run box5188_9_gram18_left_eq box5188_9_gram18_right_eq box5188_9_gram19_checked box5188_9_gram20_checked

private def box5188_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram17_right.bind (run row5188Orientation.signs 8 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032403165214321423021305120321051925062913260324031432121304210321040314321213042103210429390212130))).map Grid.toRows)
private def box5188_9_gram21_run0 : Option (Grid 12) := box5188_9_gram21_run0Rows.map Grid.ofRows
private theorem box5188_9_gram21_run0_eq : (box5188_9_gram17_right.bind (run row5188Orientation.signs 8 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032403165214321423021305120321051925062913260324031432121304210321040314321213042103210429390212130)) = box5188_9_gram21_run0 := by decide +kernel

private def box5188_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run0.bind (run row5188Orientation.signs 8 0x539754924031432175404230b265549253625062603240316521432142305120321040314321423021303210519250629132613260324031652143214230213051203210519250629132603240314321213042103210))).map Grid.toRows)
private def box5188_9_gram21_run8 : Option (Grid 12) := box5188_9_gram21_run8Rows.map Grid.ofRows
private theorem box5188_9_gram21_run8_eq : (box5188_9_gram21_run0.bind (run row5188Orientation.signs 8 0x539754924031432175404230b265549253625062603240316521432142305120321040314321423021303210519250629132613260324031652143214230213051203210519250629132603240314321213042103210)) = box5188_9_gram21_run8 := by decide +kernel

private def box5188_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run8.bind (run row5188Orientation.signs 8 0x539754924031432175404230b2655492536250626032403165214321423051203210403143214230213032105192506291326132603240316521432142302130512032105192))).map Grid.toRows)
private def box5188_9_gram21_run16 : Option (Grid 12) := box5188_9_gram21_run16Rows.map Grid.ofRows
private theorem box5188_9_gram21_run16_eq : (box5188_9_gram21_run8.bind (run row5188Orientation.signs 8 0x539754924031432175404230b2655492536250626032403165214321423051203210403143214230213032105192506291326132603240316521432142302130512032105192)) = box5188_9_gram21_run16 := by decide +kernel

private def box5188_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run16.bind (run row5188Orientation.signs 8 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032))).map Grid.toRows)
private def box5188_9_gram21_run24 : Option (Grid 12) := box5188_9_gram21_run24Rows.map Grid.ofRows
private theorem box5188_9_gram21_run24_eq : (box5188_9_gram21_run16.bind (run row5188Orientation.signs 8 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032)) = box5188_9_gram21_run24 := by decide +kernel

private def box5188_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run24.bind (run row5188Orientation.signs 8 0x539754924031432175404230b265549253625062603240316521432142305120321040314321))).map Grid.toRows)
private def box5188_9_gram21_run32 : Option (Grid 12) := box5188_9_gram21_run32Rows.map Grid.ofRows
private theorem box5188_9_gram21_run32_eq : (box5188_9_gram21_run24.bind (run row5188Orientation.signs 8 0x539754924031432175404230b265549253625062603240316521432142305120321040314321)) = box5188_9_gram21_run32 := by decide +kernel

private def box5188_9_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run32.bind (run row5188Orientation.signs 8 0x539754924031432175404230b2655492536250626032))).map Grid.toRows)
private def box5188_9_gram21_run40 : Option (Grid 12) := box5188_9_gram21_run40Rows.map Grid.ofRows
private theorem box5188_9_gram21_run40_eq : (box5188_9_gram21_run32.bind (run row5188Orientation.signs 8 0x539754924031432175404230b2655492536250626032)) = box5188_9_gram21_run40 := by decide +kernel

private def box5188_9_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_run40.bind (run row5188Orientation.signs 3 0x539754924031))).map Grid.toRows)
private def box5188_9_gram21_run48 : Option (Grid 12) := box5188_9_gram21_run48Rows.map Grid.ofRows
private theorem box5188_9_gram21_run48_eq : (box5188_9_gram21_run40.bind (run row5188Orientation.signs 3 0x539754924031)) = box5188_9_gram21_run48 := by decide +kernel

private theorem box5188_9_gram21_run : box5188_9_gram17_right.bind (run row5188Orientation.signs 51 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032403165214321423021305120321051925062913260324031432121304210321040314321213042103210429390212130) = box5188_9_gram21_run48 :=
  run_from_eq row5188Orientation.signs 8 43 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032403165214321423021305120321051925062913260324031432121304210321040314321213042103210429390212130 box5188_9_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 35 0x539754924031432175404230b265549253625062603240316521432142305120321040314321423021303210519250629132613260324031652143214230213051203210519250629132603240314321213042103210 box5188_9_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 27 0x539754924031432175404230b2655492536250626032403165214321423051203210403143214230213032105192506291326132603240316521432142302130512032105192 box5188_9_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 19 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032 box5188_9_gram21_run24_eq (run_from_eq row5188Orientation.signs 8 11 0x539754924031432175404230b265549253625062603240316521432142305120321040314321 box5188_9_gram21_run32_eq (run_from_eq row5188Orientation.signs 8 3 0x539754924031432175404230b2655492536250626032 box5188_9_gram21_run40_eq (box5188_9_gram21_run48_eq))))))

private def box5188_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram21_run48 0 0 2 9 (46206144489423) false).map Grid.toRows)
private def box5188_9_gram21_left : Option (Grid 12) := box5188_9_gram21_leftRows.map Grid.ofRows
private theorem box5188_9_gram21_left_eq : splitChild? row5188Orientation.signs box5188_9_gram21_run48 0 0 2 9 (46206144489423) false = box5188_9_gram21_left := by decide +kernel

private def box5188_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram21_run48 0 0 2 9 (46206144489423) true).map Grid.toRows)
private def box5188_9_gram21_right : Option (Grid 12) := box5188_9_gram21_rightRows.map Grid.ofRows
private theorem box5188_9_gram21_right_eq : splitChild? row5188Orientation.signs box5188_9_gram21_run48 0 0 2 9 (46206144489423) true = box5188_9_gram21_right := by decide +kernel

private def box5188_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_left.bind (run row5188Orientation.signs 8 0xb192b261b165b194b453b152652154905320b3965192509290529632913290329621))).map Grid.toRows)
private def box5188_9_gram22_run0 : Option (Grid 12) := box5188_9_gram22_run0Rows.map Grid.ofRows
private theorem box5188_9_gram22_run0_eq : (box5188_9_gram21_left.bind (run row5188Orientation.signs 8 0xb192b261b165b194b453b152652154905320b3965192509290529632913290329621)) = box5188_9_gram22_run0 := by decide +kernel

private def box5188_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram22_run0.bind (run row5188Orientation.signs 8 0xb192b261b165b194b453b152652154905320))).map Grid.toRows)
private def box5188_9_gram22_run8 : Option (Grid 12) := box5188_9_gram22_run8Rows.map Grid.ofRows
private theorem box5188_9_gram22_run8_eq : (box5188_9_gram22_run0.bind (run row5188Orientation.signs 8 0xb192b261b165b194b453b152652154905320)) = box5188_9_gram22_run8 := by decide +kernel

private def box5188_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram22_run8.bind (run row5188Orientation.signs 1 0xb192))).map Grid.toRows)
private def box5188_9_gram22_run16 : Option (Grid 12) := box5188_9_gram22_run16Rows.map Grid.ofRows
private theorem box5188_9_gram22_run16_eq : (box5188_9_gram22_run8.bind (run row5188Orientation.signs 1 0xb192)) = box5188_9_gram22_run16 := by decide +kernel

private theorem box5188_9_gram22_run : box5188_9_gram21_left.bind (run row5188Orientation.signs 17 0xb192b261b165b194b453b152652154905320b3965192509290529632913290329621) = box5188_9_gram22_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0xb192b261b165b194b453b152652154905320b3965192509290529632913290329621 box5188_9_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 1 0xb192b261b165b194b453b152652154905320 box5188_9_gram22_run8_eq (box5188_9_gram22_run16_eq))

def box5188_9_gram22 : Tree 12 := .close 17 0xb192b261b165b194b453b152652154905320b3965192509290529632913290329621
private theorem box5188_9_gram22_checked : box5188_9_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram22_run (by decide +kernel)

private def box5188_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram21_right.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b3654293549253926452963291324031432175404230))).map Grid.toRows)
private def box5188_9_gram23_run0 : Option (Grid 12) := box5188_9_gram23_run0Rows.map Grid.ofRows
private theorem box5188_9_gram23_run0_eq : (box5188_9_gram21_right.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b3654293549253926452963291324031432175404230)) = box5188_9_gram23_run0 := by decide +kernel

private def box5188_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram23_run0.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b36542935492))).map Grid.toRows)
private def box5188_9_gram23_run8 : Option (Grid 12) := box5188_9_gram23_run8Rows.map Grid.ofRows
private theorem box5188_9_gram23_run8_eq : (box5188_9_gram23_run0.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b36542935492)) = box5188_9_gram23_run8 := by decide +kernel

private def box5188_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram23_run8.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b4537543724354924031))).map Grid.toRows)
private def box5188_9_gram23_run16 : Option (Grid 12) := box5188_9_gram23_run16Rows.map Grid.ofRows
private theorem box5188_9_gram23_run16_eq : (box5188_9_gram23_run8.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397329772957293b4537543724354924031)) = box5188_9_gram23_run16 := by decide +kernel

private def box5188_9_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram23_run16.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397))).map Grid.toRows)
private def box5188_9_gram23_run24 : Option (Grid 12) := box5188_9_gram23_run24Rows.map Grid.ofRows
private theorem box5188_9_gram23_run24_eq : (box5188_9_gram23_run16.bind (run row5188Orientation.signs 8 0x416261526132513264214230213064b95397)) = box5188_9_gram23_run24 := by decide +kernel

private def box5188_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram23_run24.bind (run row5188Orientation.signs 1 0x4162))).map Grid.toRows)
private def box5188_9_gram23_run32 : Option (Grid 12) := box5188_9_gram23_run32Rows.map Grid.ofRows
private theorem box5188_9_gram23_run32_eq : (box5188_9_gram23_run24.bind (run row5188Orientation.signs 1 0x4162)) = box5188_9_gram23_run32 := by decide +kernel

private theorem box5188_9_gram23_run : box5188_9_gram21_right.bind (run row5188Orientation.signs 33 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b3654293549253926452963291324031432175404230) = box5188_9_gram23_run32 :=
  run_from_eq row5188Orientation.signs 8 25 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b3654293549253926452963291324031432175404230 box5188_9_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 17 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b36542935492 box5188_9_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 9 0x416261526132513264214230213064b95397329772957293b4537543724354924031 box5188_9_gram23_run16_eq (run_from_eq row5188Orientation.signs 8 1 0x416261526132513264214230213064b95397 box5188_9_gram23_run24_eq (box5188_9_gram23_run32_eq))))

def box5188_9_gram23 : Tree 12 := .close 33 0x416261526132513264214230213064b95397329772957293b453754372435492403196214321754042305397b3654293549253926452963291324031432175404230
private theorem box5188_9_gram23_checked : box5188_9_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram23_run (by decide +kernel)

def box5188_9_gram21 : Tree 12 := .split 51 0x539754924031432175404230b26554925362506260324031652143214230512032104031432142302130321051925062913261326032403165214321423021305120321051925062913260324031432121304210321040314321213042103210429390212130 2 9 (46206144489423) box5188_9_gram22 box5188_9_gram23
private theorem box5188_9_gram21_checked : box5188_9_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram21_run box5188_9_gram21_left_eq box5188_9_gram21_right_eq box5188_9_gram22_checked box5188_9_gram23_checked

def box5188_9_gram17 : Tree 12 := .split 1 0x5397 2 3 (83508573200288) box5188_9_gram18 box5188_9_gram21
private theorem box5188_9_gram17_checked : box5188_9_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram17_run box5188_9_gram17_left_eq box5188_9_gram17_right_eq box5188_9_gram18_checked box5188_9_gram21_checked

private def box5188_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_9_gram24_run0 : Option (Grid 12) := box5188_9_gram24_run0Rows.map Grid.ofRows
private theorem box5188_9_gram24_run0_eq : (box5188_9_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_9_gram24_run0 := by decide +kernel

private theorem box5188_9_gram24_run : box5188_9_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_9_gram24_run0 :=
  box5188_9_gram24_run0_eq

private def box5188_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram24_run0 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram24_left : Option (Grid 12) := box5188_9_gram24_leftRows.map Grid.ofRows
private theorem box5188_9_gram24_left_eq : splitChild? row5188Orientation.signs box5188_9_gram24_run0 0 0 2 3 (83508573200288) false = box5188_9_gram24_left := by decide +kernel

private def box5188_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram24_run0 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram24_right : Option (Grid 12) := box5188_9_gram24_rightRows.map Grid.ofRows
private theorem box5188_9_gram24_right_eq : splitChild? row5188Orientation.signs box5188_9_gram24_run0 0 0 2 3 (83508573200288) true = box5188_9_gram24_right := by decide +kernel

private def box5188_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram24_left.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521613021305120603232616130213051945062913260323261652161305120519421639063506296329132603232612130))).map Grid.toRows)
private def box5188_9_gram25_run0 : Option (Grid 12) := box5188_9_gram25_run0Rows.map Grid.ofRows
private theorem box5188_9_gram25_run0_eq : (box5188_9_gram24_left.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521613021305120603232616130213051945062913260323261652161305120519421639063506296329132603232612130)) = box5188_9_gram25_run0 := by decide +kernel

private def box5188_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run0.bind (run row5188Orientation.signs 8 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130213051205194506291326032326165216130213051206032326161302130519450629132603232616521613051205194))).map Grid.toRows)
private def box5188_9_gram25_run8 : Option (Grid 12) := box5188_9_gram25_run8Rows.map Grid.ofRows
private theorem box5188_9_gram25_run8_eq : (box5188_9_gram25_run0.bind (run row5188Orientation.signs 8 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130213051205194506291326032326165216130213051206032326161302130519450629132603232616521613051205194)) = box5188_9_gram25_run8 := by decide +kernel

private def box5188_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run8.bind (run row5188Orientation.signs 8 0x51635362905265215163536265212130516353629032326165216130516353626032326165212130516353623261652161302130512051945062913260323261652161302130512060323261613021305194))).map Grid.toRows)
private def box5188_9_gram25_run16 : Option (Grid 12) := box5188_9_gram25_run16Rows.map Grid.ofRows
private theorem box5188_9_gram25_run16_eq : (box5188_9_gram25_run8.bind (run row5188Orientation.signs 8 0x51635362905265215163536265212130516353629032326165216130516353626032326165212130516353623261652161302130512051945062913260323261652161302130512060323261613021305194)) = box5188_9_gram25_run16 := by decide +kernel

private def box5188_9_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run16.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521))).map Grid.toRows)
private def box5188_9_gram25_run24 : Option (Grid 12) := box5188_9_gram25_run24Rows.map Grid.ofRows
private theorem box5188_9_gram25_run24_eq : (box5188_9_gram25_run16.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521)) = box5188_9_gram25_run24 := by decide +kernel

private def box5188_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run24.bind (run row5188Orientation.signs 8 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130))).map Grid.toRows)
private def box5188_9_gram25_run32 : Option (Grid 12) := box5188_9_gram25_run32Rows.map Grid.ofRows
private theorem box5188_9_gram25_run32_eq : (box5188_9_gram25_run24.bind (run row5188Orientation.signs 8 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130)) = box5188_9_gram25_run32 := by decide +kernel

private def box5188_9_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run32.bind (run row5188Orientation.signs 8 0x51635362905265215163536265212130516353629032326165216130516353626032))).map Grid.toRows)
private def box5188_9_gram25_run40 : Option (Grid 12) := box5188_9_gram25_run40Rows.map Grid.ofRows
private theorem box5188_9_gram25_run40_eq : (box5188_9_gram25_run32.bind (run row5188Orientation.signs 8 0x51635362905265215163536265212130516353629032326165216130516353626032)) = box5188_9_gram25_run40 := by decide +kernel

private def box5188_9_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run40.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163))).map Grid.toRows)
private def box5188_9_gram25_run48 : Option (Grid 12) := box5188_9_gram25_run48Rows.map Grid.ofRows
private theorem box5188_9_gram25_run48_eq : (box5188_9_gram25_run40.bind (run row5188Orientation.signs 8 0x516353629052652151635362652121305163)) = box5188_9_gram25_run48 := by decide +kernel

private def box5188_9_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_run48.bind (run row5188Orientation.signs 1 0x5163))).map Grid.toRows)
private def box5188_9_gram25_run56 : Option (Grid 12) := box5188_9_gram25_run56Rows.map Grid.ofRows
private theorem box5188_9_gram25_run56_eq : (box5188_9_gram25_run48.bind (run row5188Orientation.signs 1 0x5163)) = box5188_9_gram25_run56 := by decide +kernel

private theorem box5188_9_gram25_run : box5188_9_gram24_left.bind (run row5188Orientation.signs 57 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521613021305120603232616130213051945062913260323261652161305120519421639063506296329132603232612130) = box5188_9_gram25_run56 :=
  run_from_eq row5188Orientation.signs 8 49 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521613021305120603232616130213051945062913260323261652161305120519421639063506296329132603232612130 box5188_9_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 41 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130213051205194506291326032326165216130213051206032326161302130519450629132603232616521613051205194 box5188_9_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 33 0x51635362905265215163536265212130516353629032326165216130516353626032326165212130516353623261652161302130512051945062913260323261652161302130512060323261613021305194 box5188_9_gram25_run16_eq (run_from_eq row5188Orientation.signs 8 25 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521 box5188_9_gram25_run24_eq (run_from_eq row5188Orientation.signs 8 17 0x5163536290526521516353626521213051635362903232616521613051635362603232616521213051635362326165216130 box5188_9_gram25_run32_eq (run_from_eq row5188Orientation.signs 8 9 0x51635362905265215163536265212130516353629032326165216130516353626032 box5188_9_gram25_run40_eq (run_from_eq row5188Orientation.signs 8 1 0x516353629052652151635362652121305163 box5188_9_gram25_run48_eq (box5188_9_gram25_run56_eq)))))))

private def box5188_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram25_run56 0 0 2 9 (46206144489423) false).map Grid.toRows)
private def box5188_9_gram25_left : Option (Grid 12) := box5188_9_gram25_leftRows.map Grid.ofRows
private theorem box5188_9_gram25_left_eq : splitChild? row5188Orientation.signs box5188_9_gram25_run56 0 0 2 9 (46206144489423) false = box5188_9_gram25_left := by decide +kernel

private def box5188_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram25_run56 0 0 2 9 (46206144489423) true).map Grid.toRows)
private def box5188_9_gram25_right : Option (Grid 12) := box5188_9_gram25_rightRows.map Grid.ofRows
private theorem box5188_9_gram25_right_eq : splitChild? row5188Orientation.signs box5188_9_gram25_run56 0 0 2 9 (46206144489423) true = box5188_9_gram25_right := by decide +kernel

private def box5188_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_left.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b79351635192509253625062965290529632913290326521))).map Grid.toRows)
private def box5188_9_gram26_run0 : Option (Grid 12) := box5188_9_gram26_run0Rows.map Grid.ofRows
private theorem box5188_9_gram26_run0_eq : (box5188_9_gram25_left.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b79351635192509253625062965290529632913290326521)) = box5188_9_gram26_run0 := by decide +kernel

private def box5188_9_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram26_run0.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b793516351925092))).map Grid.toRows)
private def box5188_9_gram26_run8 : Option (Grid 12) := box5188_9_gram26_run8Rows.map Grid.ofRows
private theorem box5188_9_gram26_run8_eq : (box5188_9_gram26_run0.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b793516351925092)) = box5188_9_gram26_run8 := by decide +kernel

private def box5188_9_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram26_run8.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490))).map Grid.toRows)
private def box5188_9_gram26_run16 : Option (Grid 12) := box5188_9_gram26_run16Rows.map Grid.ofRows
private theorem box5188_9_gram26_run16_eq : (box5188_9_gram26_run8.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490)) = box5188_9_gram26_run16 := by decide +kernel

private def box5188_9_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram26_run16.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b194))).map Grid.toRows)
private def box5188_9_gram26_run24 : Option (Grid 12) := box5188_9_gram26_run24Rows.map Grid.ofRows
private theorem box5188_9_gram26_run24_eq : (box5188_9_gram26_run16.bind (run row5188Orientation.signs 8 0xb165b19451635362b45165215490b450b165b065b194)) = box5188_9_gram26_run24 := by decide +kernel

private def box5188_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram26_run24.bind (run row5188Orientation.signs 3 0xb165b1945163))).map Grid.toRows)
private def box5188_9_gram26_run32 : Option (Grid 12) := box5188_9_gram26_run32Rows.map Grid.ofRows
private theorem box5188_9_gram26_run32_eq : (box5188_9_gram26_run24.bind (run row5188Orientation.signs 3 0xb165b1945163)) = box5188_9_gram26_run32 := by decide +kernel

private theorem box5188_9_gram26_run : box5188_9_gram25_left.bind (run row5188Orientation.signs 35 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b79351635192509253625062965290529632913290326521) = box5188_9_gram26_run32 :=
  run_from_eq row5188Orientation.signs 8 27 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b79351635192509253625062965290529632913290326521 box5188_9_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 19 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b793516351925092 box5188_9_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 11 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490 box5188_9_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 3 0xb165b19451635362b45165215490b450b165b065b194 box5188_9_gram26_run24_eq (box5188_9_gram26_run32_eq))))

def box5188_9_gram26 : Tree 12 := .close 35 0xb165b19451635362b45165215490b450b165b065b1945163b063536250629052409165215490b487b396b195b365b79351635192509253625062965290529632913290326521
private theorem box5188_9_gram26_checked : box5188_9_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram26_run (by decide +kernel)

private def box5188_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram25_right.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195b3655194516353629652913265214290))).map Grid.toRows)
private def box5188_9_gram27_run0 : Option (Grid 12) := box5188_9_gram27_run0Rows.map Grid.ofRows
private theorem box5188_9_gram27_run0_eq : (box5188_9_gram25_right.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195b3655194516353629652913265214290)) = box5188_9_gram27_run0 := by decide +kernel

private def box5188_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram27_run0.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195))).map Grid.toRows)
private def box5188_9_gram27_run8 : Option (Grid 12) := box5188_9_gram27_run8Rows.map Grid.ofRows
private theorem box5188_9_gram27_run8_eq : (box5188_9_gram27_run0.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195)) = box5188_9_gram27_run8 := by decide +kernel

private def box5188_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram27_run8.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b793))).map Grid.toRows)
private def box5188_9_gram27_run16 : Option (Grid 12) := box5188_9_gram27_run16Rows.map Grid.ofRows
private theorem box5188_9_gram27_run16_eq : (box5188_9_gram27_run8.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b793)) = box5188_9_gram27_run16 := by decide +kernel

private def box5188_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram27_run16.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194))).map Grid.toRows)
private def box5188_9_gram27_run24 : Option (Grid 12) := box5188_9_gram27_run24Rows.map Grid.ofRows
private theorem box5188_9_gram27_run24_eq : (box5188_9_gram27_run16.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b165b194b4516521b495b165b194)) = box5188_9_gram27_run24 := by decide +kernel

private def box5188_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram27_run24.bind (run row5188Orientation.signs 3 0xb261b25151b6))).map Grid.toRows)
private def box5188_9_gram27_run32 : Option (Grid 12) := box5188_9_gram27_run32Rows.map Grid.ofRows
private theorem box5188_9_gram27_run32_eq : (box5188_9_gram27_run24.bind (run row5188Orientation.signs 3 0xb261b25151b6)) = box5188_9_gram27_run32 := by decide +kernel

private theorem box5188_9_gram27_run : box5188_9_gram25_right.bind (run row5188Orientation.signs 35 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195b3655194516353629652913265214290) = box5188_9_gram27_run32 :=
  run_from_eq row5188Orientation.signs 8 27 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195b3655194516353629652913265214290 box5188_9_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 19 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195 box5188_9_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 11 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b793 box5188_9_gram27_run16_eq (run_from_eq row5188Orientation.signs 8 3 0xb261b25151b661b5b165b194b4516521b495b165b194 box5188_9_gram27_run24_eq (box5188_9_gram27_run32_eq))))

def box5188_9_gram27 : Tree 12 := .close 35 0xb261b25151b661b5b165b194b4516521b495b165b194549351635492536265214321b487b79342935163536265214321b3964295b195b3655194516353629652913265214290
private theorem box5188_9_gram27_checked : box5188_9_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram27_run (by decide +kernel)

def box5188_9_gram25 : Tree 12 := .split 57 0x516353629052652151635362652121305163536290323261652161305163536260323261652121305163536232616521613021305120519450629132603232616521613021305120603232616130213051945062913260323261652161305120519421639063506296329132603232612130 2 9 (46206144489423) box5188_9_gram26 box5188_9_gram27
private theorem box5188_9_gram25_checked : box5188_9_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram25_run box5188_9_gram25_left_eq box5188_9_gram25_right_eq box5188_9_gram26_checked box5188_9_gram27_checked

private def box5188_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram24_right.bind (run row5188Orientation.signs 8 0x429021304251403143214290512032105062905261329032425165215120519250629132603265212130512032109063519296322130321060322130))).map Grid.toRows)
private def box5188_9_gram28_run0 : Option (Grid 12) := box5188_9_gram28_run0Rows.map Grid.ofRows
private theorem box5188_9_gram28_run0_eq : (box5188_9_gram24_right.bind (run row5188Orientation.signs 8 0x429021304251403143214290512032105062905261329032425165215120519250629132603265212130512032109063519296322130321060322130)) = box5188_9_gram28_run0 := by decide +kernel

private def box5188_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram28_run0.bind (run row5188Orientation.signs 8 0x4290213042514031432142905120321050629052613290324251652151205192506291326032652121305120))).map Grid.toRows)
private def box5188_9_gram28_run8 : Option (Grid 12) := box5188_9_gram28_run8Rows.map Grid.ofRows
private theorem box5188_9_gram28_run8_eq : (box5188_9_gram28_run0.bind (run row5188Orientation.signs 8 0x4290213042514031432142905120321050629052613290324251652151205192506291326032652121305120)) = box5188_9_gram28_run8 := by decide +kernel

private def box5188_9_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram28_run8.bind (run row5188Orientation.signs 8 0x42902130425140314321429051203210506290526132903242516521))).map Grid.toRows)
private def box5188_9_gram28_run16 : Option (Grid 12) := box5188_9_gram28_run16Rows.map Grid.ofRows
private theorem box5188_9_gram28_run16_eq : (box5188_9_gram28_run8.bind (run row5188Orientation.signs 8 0x42902130425140314321429051203210506290526132903242516521)) = box5188_9_gram28_run16 := by decide +kernel

private def box5188_9_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram28_run16.bind (run row5188Orientation.signs 6 0x429021304251403143214290))).map Grid.toRows)
private def box5188_9_gram28_run24 : Option (Grid 12) := box5188_9_gram28_run24Rows.map Grid.ofRows
private theorem box5188_9_gram28_run24_eq : (box5188_9_gram28_run16.bind (run row5188Orientation.signs 6 0x429021304251403143214290)) = box5188_9_gram28_run24 := by decide +kernel

private theorem box5188_9_gram28_run : box5188_9_gram24_right.bind (run row5188Orientation.signs 30 0x429021304251403143214290512032105062905261329032425165215120519250629132603265212130512032109063519296322130321060322130) = box5188_9_gram28_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0x429021304251403143214290512032105062905261329032425165215120519250629132603265212130512032109063519296322130321060322130 box5188_9_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 14 0x4290213042514031432142905120321050629052613290324251652151205192506291326032652121305120 box5188_9_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 6 0x42902130425140314321429051203210506290526132903242516521 box5188_9_gram28_run16_eq (box5188_9_gram28_run24_eq)))

private def box5188_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram28_run24 0 0 2 9 (46206144489423) false).map Grid.toRows)
private def box5188_9_gram28_left : Option (Grid 12) := box5188_9_gram28_leftRows.map Grid.ofRows
private theorem box5188_9_gram28_left_eq : splitChild? row5188Orientation.signs box5188_9_gram28_run24 0 0 2 9 (46206144489423) false = box5188_9_gram28_left := by decide +kernel

private def box5188_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram28_run24 0 0 2 9 (46206144489423) true).map Grid.toRows)
private def box5188_9_gram28_right : Option (Grid 12) := box5188_9_gram28_rightRows.map Grid.ofRows
private theorem box5188_9_gram28_right_eq : splitChild? row5188Orientation.signs box5188_9_gram28_run24 0 0 2 9 (46206144489423) true = box5188_9_gram28_right := by decide +kernel

private def box5188_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram28_left.bind (run row5188Orientation.signs 8 0xb165b194b4535392615265214321549042905320b396b195519250929652905296329132))).map Grid.toRows)
private def box5188_9_gram29_run0 : Option (Grid 12) := box5188_9_gram29_run0Rows.map Grid.ofRows
private theorem box5188_9_gram29_run0_eq : (box5188_9_gram28_left.bind (run row5188Orientation.signs 8 0xb165b194b4535392615265214321549042905320b396b195519250929652905296329132)) = box5188_9_gram29_run0 := by decide +kernel

private def box5188_9_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b194b4535392615265214321549042905320))).map Grid.toRows)
private def box5188_9_gram29_run8 : Option (Grid 12) := box5188_9_gram29_run8Rows.map Grid.ofRows
private theorem box5188_9_gram29_run8_eq : (box5188_9_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b194b4535392615265214321549042905320)) = box5188_9_gram29_run8 := by decide +kernel

private def box5188_9_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram29_run8.bind (run row5188Orientation.signs 2 0xb165b194))).map Grid.toRows)
private def box5188_9_gram29_run16 : Option (Grid 12) := box5188_9_gram29_run16Rows.map Grid.ofRows
private theorem box5188_9_gram29_run16_eq : (box5188_9_gram29_run8.bind (run row5188Orientation.signs 2 0xb165b194)) = box5188_9_gram29_run16 := by decide +kernel

private theorem box5188_9_gram29_run : box5188_9_gram28_left.bind (run row5188Orientation.signs 18 0xb165b194b4535392615265214321549042905320b396b195519250929652905296329132) = box5188_9_gram29_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0xb165b194b4535392615265214321549042905320b396b195519250929652905296329132 box5188_9_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 2 0xb165b194b4535392615265214321549042905320 box5188_9_gram29_run8_eq (box5188_9_gram29_run16_eq))

def box5188_9_gram29 : Tree 12 := .close 18 0xb165b194b4535392615265214321549042905320b396b195519250929652905296329132
private theorem box5188_9_gram29_checked : box5188_9_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram29_run (by decide +kernel)

private def box5188_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram28_right.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b19553925192509296329132903240314321))).map Grid.toRows)
private def box5188_9_gram30_run0 : Option (Grid 12) := box5188_9_gram30_run0Rows.map Grid.ofRows
private theorem box5188_9_gram30_run0_eq : (box5188_9_gram28_right.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b19553925192509296329132903240314321)) = box5188_9_gram30_run0 := by decide +kernel

private def box5188_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram30_run0.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b195))).map Grid.toRows)
private def box5188_9_gram30_run8 : Option (Grid 12) := box5188_9_gram30_run8Rows.map Grid.ofRows
private theorem box5188_9_gram30_run8_eq : (box5188_9_gram30_run0.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b195)) = box5188_9_gram30_run8 := by decide +kernel

private def box5188_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram30_run8.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b19454934293))).map Grid.toRows)
private def box5188_9_gram30_run16 : Option (Grid 12) := box5188_9_gram30_run16Rows.map Grid.ofRows
private theorem box5188_9_gram30_run16_eq : (box5188_9_gram30_run8.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b19454934293)) = box5188_9_gram30_run16 := by decide +kernel

private def box5188_9_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram30_run16.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b4516521))).map Grid.toRows)
private def box5188_9_gram30_run24 : Option (Grid 12) := box5188_9_gram30_run24Rows.map Grid.ofRows
private theorem box5188_9_gram30_run24_eq : (box5188_9_gram30_run16.bind (run row5188Orientation.signs 8 0x51b991b651b661b5b165b194b493b4516521)) = box5188_9_gram30_run24 := by decide +kernel

private def box5188_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram30_run24.bind (run row5188Orientation.signs 1 0x51b9))).map Grid.toRows)
private def box5188_9_gram30_run32 : Option (Grid 12) := box5188_9_gram30_run32Rows.map Grid.ofRows
private theorem box5188_9_gram30_run32_eq : (box5188_9_gram30_run24.bind (run row5188Orientation.signs 1 0x51b9)) = box5188_9_gram30_run32 := by decide +kernel

private theorem box5188_9_gram30_run : box5188_9_gram28_right.bind (run row5188Orientation.signs 33 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b19553925192509296329132903240314321) = box5188_9_gram30_run32 :=
  run_from_eq row5188Orientation.signs 8 25 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b19553925192509296329132903240314321 box5188_9_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 17 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b195 box5188_9_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 9 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b19454934293 box5188_9_gram30_run16_eq (run_from_eq row5188Orientation.signs 8 1 0x51b991b651b661b5b165b194b493b4516521 box5188_9_gram30_run24_eq (box5188_9_gram30_run32_eq))))

def box5188_9_gram30 : Tree 12 := .close 33 0x51b991b651b661b5b165b194b493b451652143215120b495b365b165b194549342939621652143215490423053204295b19553925192509296329132903240314321
private theorem box5188_9_gram30_checked : box5188_9_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram30_run (by decide +kernel)

def box5188_9_gram28 : Tree 12 := .split 30 0x429021304251403143214290512032105062905261329032425165215120519250629132603265212130512032109063519296322130321060322130 2 9 (46206144489423) box5188_9_gram29 box5188_9_gram30
private theorem box5188_9_gram28_checked : box5188_9_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram28_run box5188_9_gram28_left_eq box5188_9_gram28_right_eq box5188_9_gram29_checked box5188_9_gram30_checked

def box5188_9_gram24 : Tree 12 := .split 1 0x5397 2 3 (83508573200288) box5188_9_gram25 box5188_9_gram28
private theorem box5188_9_gram24_checked : box5188_9_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram24_run box5188_9_gram24_left_eq box5188_9_gram24_right_eq box5188_9_gram25_checked box5188_9_gram28_checked

def box5188_9_gram16 : Tree 12 := .split 0 0x0 3 9 (-66759718622996) box5188_9_gram17 box5188_9_gram24
private theorem box5188_9_gram16_checked : box5188_9_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram16_run box5188_9_gram16_left_eq box5188_9_gram16_right_eq box5188_9_gram17_checked box5188_9_gram24_checked

private def box5188_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram15_right.bind (run row5188Orientation.signs 3 0x421072954295))).map Grid.toRows)
private def box5188_9_gram31_run0 : Option (Grid 12) := box5188_9_gram31_run0Rows.map Grid.ofRows
private theorem box5188_9_gram31_run0_eq : (box5188_9_gram15_right.bind (run row5188Orientation.signs 3 0x421072954295)) = box5188_9_gram31_run0 := by decide +kernel

private theorem box5188_9_gram31_run : box5188_9_gram15_right.bind (run row5188Orientation.signs 3 0x421072954295) = box5188_9_gram31_run0 :=
  box5188_9_gram31_run0_eq

private def box5188_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram31_run0 0 0 3 9 (-66759718622996) false).map Grid.toRows)
private def box5188_9_gram31_left : Option (Grid 12) := box5188_9_gram31_leftRows.map Grid.ofRows
private theorem box5188_9_gram31_left_eq : splitChild? row5188Orientation.signs box5188_9_gram31_run0 0 0 3 9 (-66759718622996) false = box5188_9_gram31_left := by decide +kernel

private def box5188_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram31_run0 0 0 3 9 (-66759718622996) true).map Grid.toRows)
private def box5188_9_gram31_right : Option (Grid 12) := box5188_9_gram31_rightRows.map Grid.ofRows
private theorem box5188_9_gram31_right_eq : splitChild? row5188Orientation.signs box5188_9_gram31_run0 0 0 3 9 (-66759718622996) true = box5188_9_gram31_right := by decide +kernel

private def box5188_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram31_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_9_gram32_run0 : Option (Grid 12) := box5188_9_gram32_run0Rows.map Grid.ofRows
private theorem box5188_9_gram32_run0_eq : (box5188_9_gram31_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_9_gram32_run0 := by decide +kernel

private theorem box5188_9_gram32_run : box5188_9_gram31_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_9_gram32_run0 :=
  box5188_9_gram32_run0_eq

private def box5188_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram32_run0 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram32_left : Option (Grid 12) := box5188_9_gram32_leftRows.map Grid.ofRows
private theorem box5188_9_gram32_left_eq : splitChild? row5188Orientation.signs box5188_9_gram32_run0 0 0 2 3 (83508573200288) false = box5188_9_gram32_left := by decide +kernel

private def box5188_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram32_run0 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram32_right : Option (Grid 12) := box5188_9_gram32_rightRows.map Grid.ofRows
private theorem box5188_9_gram32_right_eq : splitChild? row5188Orientation.signs box5188_9_gram32_run0 0 0 2 3 (83508573200288) true = box5188_9_gram32_right := by decide +kernel

private def box5188_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram32_left.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957293514275404230724354925062326140314321427061304210603240314321421021634031432172302130))).map Grid.toRows)
private def box5188_9_gram33_run0 : Option (Grid 12) := box5188_9_gram33_run0Rows.map Grid.ofRows
private theorem box5188_9_gram33_run0_eq : (box5188_9_gram32_left.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957293514275404230724354925062326140314321427061304210603240314321421021634031432172302130)) = box5188_9_gram33_run0 := by decide +kernel

private def box5188_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram33_run0.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521432142302130512053973297729572935142754042307243549250623261403143214270613042106032))).map Grid.toRows)
private def box5188_9_gram33_run8 : Option (Grid 12) := box5188_9_gram33_run8Rows.map Grid.ofRows
private theorem box5188_9_gram33_run8_eq : (box5188_9_gram33_run0.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521432142302130512053973297729572935142754042307243549250623261403143214270613042106032)) = box5188_9_gram33_run8 := by decide +kernel

private def box5188_9_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram33_run8.bind (run row5188Orientation.signs 8 0x729572939273754354929372536265214321423021305120539732977295729351427540423072435492))).map Grid.toRows)
private def box5188_9_gram33_run16 : Option (Grid 12) := box5188_9_gram33_run16Rows.map Grid.ofRows
private theorem box5188_9_gram33_run16_eq : (box5188_9_gram33_run8.bind (run row5188Orientation.signs 8 0x729572939273754354929372536265214321423021305120539732977295729351427540423072435492)) = box5188_9_gram33_run16 := by decide +kernel

private def box5188_9_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram33_run16.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397))).map Grid.toRows)
private def box5188_9_gram33_run24 : Option (Grid 12) := box5188_9_gram33_run24Rows.map Grid.ofRows
private theorem box5188_9_gram33_run24_eq : (box5188_9_gram33_run16.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397)) = box5188_9_gram33_run24 := by decide +kernel

private def box5188_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram33_run24.bind (run row5188Orientation.signs 5 0x72957293927375435492))).map Grid.toRows)
private def box5188_9_gram33_run32 : Option (Grid 12) := box5188_9_gram33_run32Rows.map Grid.ofRows
private theorem box5188_9_gram33_run32_eq : (box5188_9_gram33_run24.bind (run row5188Orientation.signs 5 0x72957293927375435492)) = box5188_9_gram33_run32 := by decide +kernel

private theorem box5188_9_gram33_run : box5188_9_gram32_left.bind (run row5188Orientation.signs 37 0x7295729392737543549293725362652143214230213051205397329772957293514275404230724354925062326140314321427061304210603240314321421021634031432172302130) = box5188_9_gram33_run32 :=
  run_from_eq row5188Orientation.signs 8 29 0x7295729392737543549293725362652143214230213051205397329772957293514275404230724354925062326140314321427061304210603240314321421021634031432172302130 box5188_9_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 21 0x72957293927375435492937253626521432142302130512053973297729572935142754042307243549250623261403143214270613042106032 box5188_9_gram33_run8_eq (run_from_eq row5188Orientation.signs 8 13 0x729572939273754354929372536265214321423021305120539732977295729351427540423072435492 box5188_9_gram33_run16_eq (run_from_eq row5188Orientation.signs 8 5 0x7295729392737543549293725362652143214230213051205397 box5188_9_gram33_run24_eq (box5188_9_gram33_run32_eq))))

def box5188_9_gram33 : Tree 12 := .close 37 0x7295729392737543549293725362652143214230213051205397329772957293514275404230724354925062326140314321427061304210603240314321421021634031432172302130
private theorem box5188_9_gram33_checked : box5188_9_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram33_run (by decide +kernel)

private def box5188_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram32_right.bind (run row5188Orientation.signs 8 0x937293525321321053977295729375437243549251925362914251426521432142302130512032105192506291326032403143212130421032102130))).map Grid.toRows)
private def box5188_9_gram34_run0 : Option (Grid 12) := box5188_9_gram34_run0Rows.map Grid.ofRows
private theorem box5188_9_gram34_run0_eq : (box5188_9_gram32_right.bind (run row5188Orientation.signs 8 0x937293525321321053977295729375437243549251925362914251426521432142302130512032105192506291326032403143212130421032102130)) = box5188_9_gram34_run0 := by decide +kernel

private def box5188_9_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram34_run0.bind (run row5188Orientation.signs 8 0x9372935253213210539772957293754372435492519253629142514265214321423021305120321051925062))).map Grid.toRows)
private def box5188_9_gram34_run8 : Option (Grid 12) := box5188_9_gram34_run8Rows.map Grid.ofRows
private theorem box5188_9_gram34_run8_eq : (box5188_9_gram34_run0.bind (run row5188Orientation.signs 8 0x9372935253213210539772957293754372435492519253629142514265214321423021305120321051925062)) = box5188_9_gram34_run8 := by decide +kernel

private def box5188_9_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram34_run8.bind (run row5188Orientation.signs 8 0x93729352532132105397729572937543724354925192536291425142))).map Grid.toRows)
private def box5188_9_gram34_run16 : Option (Grid 12) := box5188_9_gram34_run16Rows.map Grid.ofRows
private theorem box5188_9_gram34_run16_eq : (box5188_9_gram34_run8.bind (run row5188Orientation.signs 8 0x93729352532132105397729572937543724354925192536291425142)) = box5188_9_gram34_run16 := by decide +kernel

private def box5188_9_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram34_run16.bind (run row5188Orientation.signs 6 0x937293525321321053977295))).map Grid.toRows)
private def box5188_9_gram34_run24 : Option (Grid 12) := box5188_9_gram34_run24Rows.map Grid.ofRows
private theorem box5188_9_gram34_run24_eq : (box5188_9_gram34_run16.bind (run row5188Orientation.signs 6 0x937293525321321053977295)) = box5188_9_gram34_run24 := by decide +kernel

private theorem box5188_9_gram34_run : box5188_9_gram32_right.bind (run row5188Orientation.signs 30 0x937293525321321053977295729375437243549251925362914251426521432142302130512032105192506291326032403143212130421032102130) = box5188_9_gram34_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0x937293525321321053977295729375437243549251925362914251426521432142302130512032105192506291326032403143212130421032102130 box5188_9_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 14 0x9372935253213210539772957293754372435492519253629142514265214321423021305120321051925062 box5188_9_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 6 0x93729352532132105397729572937543724354925192536291425142 box5188_9_gram34_run16_eq (box5188_9_gram34_run24_eq)))

def box5188_9_gram34 : Tree 12 := .close 30 0x937293525321321053977295729375437243549251925362914251426521432142302130512032105192506291326032403143212130421032102130
private theorem box5188_9_gram34_checked : box5188_9_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram34_run (by decide +kernel)

def box5188_9_gram32 : Tree 12 := .split 1 0x5397 2 3 (83508573200288) box5188_9_gram33 box5188_9_gram34
private theorem box5188_9_gram32_checked : box5188_9_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram32_run box5188_9_gram32_left_eq box5188_9_gram32_right_eq box5188_9_gram33_checked box5188_9_gram34_checked

private def box5188_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram31_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_9_gram35_run0 : Option (Grid 12) := box5188_9_gram35_run0Rows.map Grid.ofRows
private theorem box5188_9_gram35_run0_eq : (box5188_9_gram31_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_9_gram35_run0 := by decide +kernel

private theorem box5188_9_gram35_run : box5188_9_gram31_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_9_gram35_run0 :=
  box5188_9_gram35_run0_eq

private def box5188_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram35_run0 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram35_left : Option (Grid 12) := box5188_9_gram35_leftRows.map Grid.ofRows
private theorem box5188_9_gram35_left_eq : splitChild? row5188Orientation.signs box5188_9_gram35_run0 0 0 2 3 (83508573200288) false = box5188_9_gram35_left := by decide +kernel

private def box5188_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram35_run0 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram35_right : Option (Grid 12) := box5188_9_gram35_rightRows.map Grid.ofRows
private theorem box5188_9_gram35_right_eq : splitChild? row5188Orientation.signs box5188_9_gram35_run0 0 0 2 3 (83508573200288) true = box5188_9_gram35_right := by decide +kernel

private def box5188_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram35_left.bind (run row5188Orientation.signs 8 0x10737142704242714031432121307295329553744273754343727432713243217295759454934293724354925392432142935362652143215120421051942163506291326032))).map Grid.toRows)
private def box5188_9_gram36_run0 : Option (Grid 12) := box5188_9_gram36_run0Rows.map Grid.ofRows
private theorem box5188_9_gram36_run0_eq : (box5188_9_gram35_left.bind (run row5188Orientation.signs 8 0x10737142704242714031432121307295329553744273754343727432713243217295759454934293724354925392432142935362652143215120421051942163506291326032)) = box5188_9_gram36_run0 := by decide +kernel

private def box5188_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram36_run0.bind (run row5188Orientation.signs 8 0x107371427042427140314321213072953295537442737543437274327132432172957594549342937243549253924321429353626521))).map Grid.toRows)
private def box5188_9_gram36_run8 : Option (Grid 12) := box5188_9_gram36_run8Rows.map Grid.ofRows
private theorem box5188_9_gram36_run8_eq : (box5188_9_gram36_run0.bind (run row5188Orientation.signs 8 0x107371427042427140314321213072953295537442737543437274327132432172957594549342937243549253924321429353626521)) = box5188_9_gram36_run8 := by decide +kernel

private def box5188_9_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram36_run8.bind (run row5188Orientation.signs 8 0x1073714270424271403143212130729532955374427375434372743271324321729575945493))).map Grid.toRows)
private def box5188_9_gram36_run16 : Option (Grid 12) := box5188_9_gram36_run16Rows.map Grid.ofRows
private theorem box5188_9_gram36_run16_eq : (box5188_9_gram36_run8.bind (run row5188Orientation.signs 8 0x1073714270424271403143212130729532955374427375434372743271324321729575945493)) = box5188_9_gram36_run16 := by decide +kernel

private def box5188_9_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram36_run16.bind (run row5188Orientation.signs 8 0x10737142704242714031432121307295329553744273))).map Grid.toRows)
private def box5188_9_gram36_run24 : Option (Grid 12) := box5188_9_gram36_run24Rows.map Grid.ofRows
private theorem box5188_9_gram36_run24_eq : (box5188_9_gram36_run16.bind (run row5188Orientation.signs 8 0x10737142704242714031432121307295329553744273)) = box5188_9_gram36_run24 := by decide +kernel

private def box5188_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram36_run24.bind (run row5188Orientation.signs 3 0x107371427042))).map Grid.toRows)
private def box5188_9_gram36_run32 : Option (Grid 12) := box5188_9_gram36_run32Rows.map Grid.ofRows
private theorem box5188_9_gram36_run32_eq : (box5188_9_gram36_run24.bind (run row5188Orientation.signs 3 0x107371427042)) = box5188_9_gram36_run32 := by decide +kernel

private theorem box5188_9_gram36_run : box5188_9_gram35_left.bind (run row5188Orientation.signs 35 0x10737142704242714031432121307295329553744273754343727432713243217295759454934293724354925392432142935362652143215120421051942163506291326032) = box5188_9_gram36_run32 :=
  run_from_eq row5188Orientation.signs 8 27 0x10737142704242714031432121307295329553744273754343727432713243217295759454934293724354925392432142935362652143215120421051942163506291326032 box5188_9_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 19 0x107371427042427140314321213072953295537442737543437274327132432172957594549342937243549253924321429353626521 box5188_9_gram36_run8_eq (run_from_eq row5188Orientation.signs 8 11 0x1073714270424271403143212130729532955374427375434372743271324321729575945493 box5188_9_gram36_run16_eq (run_from_eq row5188Orientation.signs 8 3 0x10737142704242714031432121307295329553744273 box5188_9_gram36_run24_eq (box5188_9_gram36_run32_eq))))

def box5188_9_gram36 : Tree 12 := .close 35 0x10737142704242714031432121307295329553744273754343727432713243217295759454934293724354925392432142935362652143215120421051942163506291326032
private theorem box5188_9_gram36_checked : box5188_9_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram36_run (by decide +kernel)

private def box5188_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram35_right.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b0625062403196216521432140214230213051203210519491326032403143212130421032102130))).map Grid.toRows)
private def box5188_9_gram37_run0 : Option (Grid 12) := box5188_9_gram37_run0Rows.map Grid.ofRows
private theorem box5188_9_gram37_run0_eq : (box5188_9_gram35_right.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b0625062403196216521432140214230213051203210519491326032403143212130421032102130)) = box5188_9_gram37_run0 := by decide +kernel

private def box5188_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run0.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b06250624031962165214321402142302130512032105194))).map Grid.toRows)
private def box5188_9_gram37_run8 : Option (Grid 12) := box5188_9_gram37_run8Rows.map Grid.ofRows
private theorem box5188_9_gram37_run8_eq : (box5188_9_gram37_run0.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b06250624031962165214321402142302130512032105194)) = box5188_9_gram37_run8 := by decide +kernel

private def box5188_9_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run8.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b062506240319621))).map Grid.toRows)
private def box5188_9_gram37_run16 : Option (Grid 12) := box5188_9_gram37_run16Rows.map Grid.ofRows
private theorem box5188_9_gram37_run16_eq : (box5188_9_gram37_run8.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b062506240319621)) = box5188_9_gram37_run16 := by decide +kernel

private def box5188_9_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run16.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b35454937243))).map Grid.toRows)
private def box5188_9_gram37_run24 : Option (Grid 12) := box5188_9_gram37_run24Rows.map Grid.ofRows
private theorem box5188_9_gram37_run24_eq : (box5188_9_gram37_run16.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b35454937243)) = box5188_9_gram37_run24 := by decide +kernel

private def box5188_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run24.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396))).map Grid.toRows)
private def box5188_9_gram37_run32 : Option (Grid 12) := box5188_9_gram37_run32Rows.map Grid.ofRows
private theorem box5188_9_gram37_run32_eq : (box5188_9_gram37_run24.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396)) = box5188_9_gram37_run32 := by decide +kernel

private def box5188_9_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run32.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b76370439172714276327432713240324031))).map Grid.toRows)
private def box5188_9_gram37_run40 : Option (Grid 12) := box5188_9_gram37_run40Rows.map Grid.ofRows
private theorem box5188_9_gram37_run40_eq : (box5188_9_gram37_run32.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b76370439172714276327432713240324031)) = box5188_9_gram37_run40 := by decide +kernel

private def box5188_9_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run40.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763))).map Grid.toRows)
private def box5188_9_gram37_run48 : Option (Grid 12) := box5188_9_gram37_run48Rows.map Grid.ofRows
private theorem box5188_9_gram37_run48_eq : (box5188_9_gram37_run40.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763)) = box5188_9_gram37_run48 := by decide +kernel

private def box5188_9_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram37_run48.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271))).map Grid.toRows)
private def box5188_9_gram37_run56 : Option (Grid 12) := box5188_9_gram37_run56Rows.map Grid.ofRows
private theorem box5188_9_gram37_run56_eq : (box5188_9_gram37_run48.bind (run row5188Orientation.signs 8 0xb054549350b2b472b052503240324271)) = box5188_9_gram37_run56 := by decide +kernel

private theorem box5188_9_gram37_run : box5188_9_gram35_right.bind (run row5188Orientation.signs 64 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b0625062403196216521432140214230213051203210519491326032403143212130421032102130) = box5188_9_gram37_run56 :=
  run_from_eq row5188Orientation.signs 8 56 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b0625062403196216521432140214230213051203210519491326032403143212130421032102130 box5188_9_gram37_run0_eq (run_from_eq row5188Orientation.signs 8 48 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b06250624031962165214321402142302130512032105194 box5188_9_gram37_run8_eq (run_from_eq row5188Orientation.signs 8 40 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b062506240319621 box5188_9_gram37_run16_eq (run_from_eq row5188Orientation.signs 8 32 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b35454937243 box5188_9_gram37_run24_eq (run_from_eq row5188Orientation.signs 8 24 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396 box5188_9_gram37_run32_eq (run_from_eq row5188Orientation.signs 8 16 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b76370439172714276327432713240324031 box5188_9_gram37_run40_eq (run_from_eq row5188Orientation.signs 8 8 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763 box5188_9_gram37_run48_eq (box5188_9_gram37_run56_eq)))))))

def box5188_9_gram37 : Tree 12 := .close 64 0xb054549350b2b472b052503240324271b261b19453745074b0545493b173b763704391727142763274327132403240317621432175404230213053203210b396b4957295b26575945074b354549372437043549253925362b0625062403196216521432140214230213051203210519491326032403143212130421032102130
private theorem box5188_9_gram37_checked : box5188_9_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram37_run (by decide +kernel)

def box5188_9_gram35 : Tree 12 := .split 1 0x5397 2 3 (83508573200288) box5188_9_gram36 box5188_9_gram37
private theorem box5188_9_gram35_checked : box5188_9_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram35_run box5188_9_gram35_left_eq box5188_9_gram35_right_eq box5188_9_gram36_checked box5188_9_gram37_checked

def box5188_9_gram31 : Tree 12 := .split 3 0x421072954295 3 9 (-66759718622996) box5188_9_gram32 box5188_9_gram35
private theorem box5188_9_gram31_checked : box5188_9_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram31_run box5188_9_gram31_left_eq box5188_9_gram31_right_eq box5188_9_gram32_checked box5188_9_gram35_checked

def box5188_9_gram15 : Tree 12 := .split 0 0x0 2 9 (69094882116933) box5188_9_gram16 box5188_9_gram31
theorem box5188_9_gram15_checked : box5188_9_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram15_run box5188_9_gram15_left_eq box5188_9_gram15_right_eq box5188_9_gram16_checked box5188_9_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

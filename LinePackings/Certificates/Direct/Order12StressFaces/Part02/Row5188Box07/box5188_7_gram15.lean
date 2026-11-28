module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.Bounds

/-! # Gram checks for row 5188 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_7_gram15_run : box5188_7_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_7_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_7_gram1_right

private def box5188_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_right 0 0 2 9 (67545793703079) false).map Grid.toRows)
private def box5188_7_gram15_left : Option (Grid 12) := box5188_7_gram15_leftRows.map Grid.ofRows
private theorem box5188_7_gram15_left_eq : splitChild? row5188Orientation.signs box5188_7_gram1_right 0 0 2 9 (67545793703079) false = box5188_7_gram15_left := by decide +kernel

private def box5188_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_right 0 0 2 9 (67545793703079) true).map Grid.toRows)
private def box5188_7_gram15_right : Option (Grid 12) := box5188_7_gram15_rightRows.map Grid.ofRows
private theorem box5188_7_gram15_right_eq : splitChild? row5188Orientation.signs box5188_7_gram1_right 0 0 2 9 (67545793703079) true = box5188_7_gram15_right := by decide +kernel

private theorem box5188_7_gram16_run : box5188_7_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_7_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_7_gram15_left

private def box5188_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram15_left 0 0 3 9 (-65645591764565) false).map Grid.toRows)
private def box5188_7_gram16_left : Option (Grid 12) := box5188_7_gram16_leftRows.map Grid.ofRows
private theorem box5188_7_gram16_left_eq : splitChild? row5188Orientation.signs box5188_7_gram15_left 0 0 3 9 (-65645591764565) false = box5188_7_gram16_left := by decide +kernel

private def box5188_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram15_left 0 0 3 9 (-65645591764565) true).map Grid.toRows)
private def box5188_7_gram16_right : Option (Grid 12) := box5188_7_gram16_rightRows.map Grid.ofRows
private theorem box5188_7_gram16_right_eq : splitChild? row5188Orientation.signs box5188_7_gram15_left 0 0 3 9 (-65645591764565) true = box5188_7_gram16_right := by decide +kernel

private def box5188_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_7_gram17_run0 : Option (Grid 12) := box5188_7_gram17_run0Rows.map Grid.ofRows
private theorem box5188_7_gram17_run0_eq : (box5188_7_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_7_gram17_run0 := by decide +kernel

private theorem box5188_7_gram17_run : box5188_7_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_7_gram17_run0 :=
  box5188_7_gram17_run0_eq

private def box5188_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram17_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5188_7_gram17_left : Option (Grid 12) := box5188_7_gram17_leftRows.map Grid.ofRows
private theorem box5188_7_gram17_left_eq : splitChild? row5188Orientation.signs box5188_7_gram17_run0 0 0 2 3 (81964125010849) false = box5188_7_gram17_left := by decide +kernel

private def box5188_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram17_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5188_7_gram17_right : Option (Grid 12) := box5188_7_gram17_rightRows.map Grid.ofRows
private theorem box5188_7_gram17_right_eq : splitChild? row5188Orientation.signs box5188_7_gram17_run0 0 0 2 3 (81964125010849) true = box5188_7_gram17_right := by decide +kernel

private def box5188_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram17_left.bind (run row5188Orientation.signs 8 0x21305120506232616521213051205362506260323261652161302130512051925062913260323261613272302130))).map Grid.toRows)
private def box5188_7_gram18_run0 : Option (Grid 12) := box5188_7_gram18_run0Rows.map Grid.ofRows
private theorem box5188_7_gram18_run0_eq : (box5188_7_gram17_left.bind (run row5188Orientation.signs 8 0x21305120506232616521213051205362506260323261652161302130512051925062913260323261613272302130)) = box5188_7_gram18_run0 := by decide +kernel

private def box5188_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205062326165212130512053625062603232616521613021305120))).map Grid.toRows)
private def box5188_7_gram18_run8 : Option (Grid 12) := box5188_7_gram18_run8Rows.map Grid.ofRows
private theorem box5188_7_gram18_run8_eq : (box5188_7_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205062326165212130512053625062603232616521613021305120)) = box5188_7_gram18_run8 := by decide +kernel

private def box5188_7_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram18_run8.bind (run row5188Orientation.signs 7 0x2130512050623261652121305120))).map Grid.toRows)
private def box5188_7_gram18_run16 : Option (Grid 12) := box5188_7_gram18_run16Rows.map Grid.ofRows
private theorem box5188_7_gram18_run16_eq : (box5188_7_gram18_run8.bind (run row5188Orientation.signs 7 0x2130512050623261652121305120)) = box5188_7_gram18_run16 := by decide +kernel

private theorem box5188_7_gram18_run : box5188_7_gram17_left.bind (run row5188Orientation.signs 23 0x21305120506232616521213051205362506260323261652161302130512051925062913260323261613272302130) = box5188_7_gram18_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x21305120506232616521213051205362506260323261652161302130512051925062913260323261613272302130 box5188_7_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x213051205062326165212130512053625062603232616521613021305120 box5188_7_gram18_run8_eq (box5188_7_gram18_run16_eq))

private def box5188_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram18_run16 0 0 2 9 (44346197587929) false).map Grid.toRows)
private def box5188_7_gram18_left : Option (Grid 12) := box5188_7_gram18_leftRows.map Grid.ofRows
private theorem box5188_7_gram18_left_eq : splitChild? row5188Orientation.signs box5188_7_gram18_run16 0 0 2 9 (44346197587929) false = box5188_7_gram18_left := by decide +kernel

private def box5188_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram18_run16 0 0 2 9 (44346197587929) true).map Grid.toRows)
private def box5188_7_gram18_right : Option (Grid 12) := box5188_7_gram18_rightRows.map Grid.ofRows
private theorem box5188_7_gram18_right_eq : splitChild? row5188Orientation.signs box5188_7_gram18_run16 0 0 2 9 (44346197587929) true = box5188_7_gram18_right := by decide +kernel

private def box5188_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram18_left.bind (run row5188Orientation.signs 8 0x10636152513253977521729572935192))).map Grid.toRows)
private def box5188_7_gram19_run0 : Option (Grid 12) := box5188_7_gram19_run0Rows.map Grid.ofRows
private theorem box5188_7_gram19_run0_eq : (box5188_7_gram18_left.bind (run row5188Orientation.signs 8 0x10636152513253977521729572935192)) = box5188_7_gram19_run0 := by decide +kernel

private theorem box5188_7_gram19_run : box5188_7_gram18_left.bind (run row5188Orientation.signs 8 0x10636152513253977521729572935192) = box5188_7_gram19_run0 :=
  box5188_7_gram19_run0_eq

def box5188_7_gram19 : Tree 12 := .close 8 0x10636152513253977521729572935192
private theorem box5188_7_gram19_checked : box5188_7_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram19_run (by decide +kernel)

private def box5188_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram18_right.bind (run row5188Orientation.signs 8 0x503250212130539732977295756350627621752165215397729576935192713251329621752172955163539251929132))).map Grid.toRows)
private def box5188_7_gram20_run0 : Option (Grid 12) := box5188_7_gram20_run0Rows.map Grid.ofRows
private theorem box5188_7_gram20_run0_eq : (box5188_7_gram18_right.bind (run row5188Orientation.signs 8 0x503250212130539732977295756350627621752165215397729576935192713251329621752172955163539251929132)) = box5188_7_gram20_run0 := by decide +kernel

private def box5188_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram20_run0.bind (run row5188Orientation.signs 8 0x5032502121305397329772957563506276217521652153977295769351927132))).map Grid.toRows)
private def box5188_7_gram20_run8 : Option (Grid 12) := box5188_7_gram20_run8Rows.map Grid.ofRows
private theorem box5188_7_gram20_run8_eq : (box5188_7_gram20_run0.bind (run row5188Orientation.signs 8 0x5032502121305397329772957563506276217521652153977295769351927132)) = box5188_7_gram20_run8 := by decide +kernel

private def box5188_7_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram20_run8.bind (run row5188Orientation.signs 8 0x50325021213053973297729575635062))).map Grid.toRows)
private def box5188_7_gram20_run16 : Option (Grid 12) := box5188_7_gram20_run16Rows.map Grid.ofRows
private theorem box5188_7_gram20_run16_eq : (box5188_7_gram20_run8.bind (run row5188Orientation.signs 8 0x50325021213053973297729575635062)) = box5188_7_gram20_run16 := by decide +kernel

private theorem box5188_7_gram20_run : box5188_7_gram18_right.bind (run row5188Orientation.signs 24 0x503250212130539732977295756350627621752165215397729576935192713251329621752172955163539251929132) = box5188_7_gram20_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x503250212130539732977295756350627621752165215397729576935192713251329621752172955163539251929132 box5188_7_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x5032502121305397329772957563506276217521652153977295769351927132 box5188_7_gram20_run8_eq (box5188_7_gram20_run16_eq))

def box5188_7_gram20 : Tree 12 := .close 24 0x503250212130539732977295756350627621752165215397729576935192713251329621752172955163539251929132
private theorem box5188_7_gram20_checked : box5188_7_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram20_run (by decide +kernel)

def box5188_7_gram18 : Tree 12 := .split 23 0x21305120506232616521213051205362506260323261652161302130512051925062913260323261613272302130 2 9 (44346197587929) box5188_7_gram19 box5188_7_gram20
private theorem box5188_7_gram18_checked : box5188_7_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram18_run box5188_7_gram18_left_eq box5188_7_gram18_right_eq box5188_7_gram19_checked box5188_7_gram20_checked

private def box5188_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram17_right.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230213051203210432142302130321051925062913260324031432121304210321040314321213042103210429390212130))).map Grid.toRows)
private def box5188_7_gram21_run0 : Option (Grid 12) := box5188_7_gram21_run0Rows.map Grid.ofRows
private theorem box5188_7_gram21_run0_eq : (box5188_7_gram17_right.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230213051203210432142302130321051925062913260324031432121304210321040314321213042103210429390212130)) = box5188_7_gram21_run0 := by decide +kernel

private def box5188_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run0.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132603240316521432142304031432142302130512032104321423021303210519250629132603240314321213042103210))).map Grid.toRows)
private def box5188_7_gram21_run8 : Option (Grid 12) := box5188_7_gram21_run8Rows.map Grid.ofRows
private theorem box5188_7_gram21_run8_eq : (box5188_7_gram21_run0.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132603240316521432142304031432142302130512032104321423021303210519250629132603240314321213042103210)) = box5188_7_gram21_run8 := by decide +kernel

private def box5188_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run8.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031432142302130321051925062913261326032403165214321423040314321423021305120321043214230213032105192))).map Grid.toRows)
private def box5188_7_gram21_run16 : Option (Grid 12) := box5188_7_gram21_run16Rows.map Grid.ofRows
private theorem box5188_7_gram21_run16_eq : (box5188_7_gram21_run8.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031432142302130321051925062913261326032403165214321423040314321423021305120321043214230213032105192)) = box5188_7_gram21_run16 := by decide +kernel

private def box5188_7_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run16.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230))).map Grid.toRows)
private def box5188_7_gram21_run24 : Option (Grid 12) := box5188_7_gram21_run24Rows.map Grid.ofRows
private theorem box5188_7_gram21_run24_eq : (box5188_7_gram21_run16.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230)) = box5188_7_gram21_run24 := by decide +kernel

private def box5188_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run24.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132))).map Grid.toRows)
private def box5188_7_gram21_run32 : Option (Grid 12) := box5188_7_gram21_run32Rows.map Grid.ofRows
private theorem box5188_7_gram21_run32_eq : (box5188_7_gram21_run24.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132)) = box5188_7_gram21_run32 := by decide +kernel

private def box5188_7_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run32.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031))).map Grid.toRows)
private def box5188_7_gram21_run40 : Option (Grid 12) := box5188_7_gram21_run40Rows.map Grid.ofRows
private theorem box5188_7_gram21_run40_eq : (box5188_7_gram21_run32.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031)) = box5188_7_gram21_run40 := by decide +kernel

private def box5188_7_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run40.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032))).map Grid.toRows)
private def box5188_7_gram21_run48 : Option (Grid 12) := box5188_7_gram21_run48Rows.map Grid.ofRows
private theorem box5188_7_gram21_run48_eq : (box5188_7_gram21_run40.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032)) = box5188_7_gram21_run48 := by decide +kernel

private def box5188_7_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run48.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540))).map Grid.toRows)
private def box5188_7_gram21_run56 : Option (Grid 12) := box5188_7_gram21_run56Rows.map Grid.ofRows
private theorem box5188_7_gram21_run56_eq : (box5188_7_gram21_run48.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397b2655492536250624031652143217540)) = box5188_7_gram21_run56 := by decide +kernel

private def box5188_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_run56.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397))).map Grid.toRows)
private def box5188_7_gram21_run64 : Option (Grid 12) := box5188_7_gram21_run64Rows.map Grid.ofRows
private theorem box5188_7_gram21_run64_eq : (box5188_7_gram21_run56.bind (run row5188Orientation.signs 8 0x5397b365549240314321754042305397)) = box5188_7_gram21_run64 := by decide +kernel

private theorem box5188_7_gram21_run : box5188_7_gram17_right.bind (run row5188Orientation.signs 72 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230213051203210432142302130321051925062913260324031432121304210321040314321213042103210429390212130) = box5188_7_gram21_run64 :=
  run_from_eq row5188Orientation.signs 8 64 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230213051203210432142302130321051925062913260324031432121304210321040314321213042103210429390212130 box5188_7_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 56 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132603240316521432142304031432142302130512032104321423021303210519250629132603240314321213042103210 box5188_7_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 48 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031432142302130321051925062913261326032403165214321423040314321423021305120321043214230213032105192 box5188_7_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 40 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230 box5188_7_gram21_run24_eq (run_from_eq row5188Orientation.signs 8 32 0x5397b365549240314321754042305397b2655492536250624031652143217540423051205492519250629132613260324031652143214230213051203210403143214230213032105192506291326132 box5188_7_gram21_run32_eq (run_from_eq row5188Orientation.signs 8 24 0x5397b365549240314321754042305397b26554925362506240316521432175404230512054925192506291326132603240316521432142302130512032104031 box5188_7_gram21_run40_eq (run_from_eq row5188Orientation.signs 8 16 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032 box5188_7_gram21_run48_eq (run_from_eq row5188Orientation.signs 8 8 0x5397b365549240314321754042305397b2655492536250624031652143217540 box5188_7_gram21_run56_eq (box5188_7_gram21_run64_eq))))))))

private def box5188_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram21_run64 0 0 2 9 (44346197587929) false).map Grid.toRows)
private def box5188_7_gram21_left : Option (Grid 12) := box5188_7_gram21_leftRows.map Grid.ofRows
private theorem box5188_7_gram21_left_eq : splitChild? row5188Orientation.signs box5188_7_gram21_run64 0 0 2 9 (44346197587929) false = box5188_7_gram21_left := by decide +kernel

private def box5188_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram21_run64 0 0 2 9 (44346197587929) true).map Grid.toRows)
private def box5188_7_gram21_right : Option (Grid 12) := box5188_7_gram21_rightRows.map Grid.ofRows
private theorem box5188_7_gram21_right_eq : splitChild? row5188Orientation.signs box5188_7_gram21_run64 0 0 2 9 (44346197587929) true = box5188_7_gram21_right := by decide +kernel

private def box5188_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_left.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b453549251925092905291329032432175404230))).map Grid.toRows)
private def box5188_7_gram22_run0 : Option (Grid 12) := box5188_7_gram22_run0Rows.map Grid.ofRows
private theorem box5188_7_gram22_run0_eq : (box5188_7_gram21_left.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b453549251925092905291329032432175404230)) = box5188_7_gram22_run0 := by decide +kernel

private def box5188_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram22_run0.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b4535492))).map Grid.toRows)
private def box5188_7_gram22_run8 : Option (Grid 12) := box5188_7_gram22_run8Rows.map Grid.ofRows
private theorem box5188_7_gram22_run8_eq : (box5188_7_gram22_run0.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b4535492)) = box5188_7_gram22_run8 := by decide +kernel

private def box5188_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram22_run8.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521))).map Grid.toRows)
private def box5188_7_gram22_run16 : Option (Grid 12) := box5188_7_gram22_run16Rows.map Grid.ofRows
private theorem box5188_7_gram22_run16_eq : (box5188_7_gram22_run8.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b192b362b1629652b152b2616521)) = box5188_7_gram22_run16 := by decide +kernel

private def box5188_7_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram22_run16.bind (run row5188Orientation.signs 4 0x21b991b661b5b194))).map Grid.toRows)
private def box5188_7_gram22_run24 : Option (Grid 12) := box5188_7_gram22_run24Rows.map Grid.ofRows
private theorem box5188_7_gram22_run24_eq : (box5188_7_gram22_run16.bind (run row5188Orientation.signs 4 0x21b991b661b5b194)) = box5188_7_gram22_run24 := by decide +kernel

private theorem box5188_7_gram22_run : box5188_7_gram21_left.bind (run row5188Orientation.signs 28 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b453549251925092905291329032432175404230) = box5188_7_gram22_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b453549251925092905291329032432175404230 box5188_7_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b4535492 box5188_7_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x21b991b661b5b194b453b192b362b1629652b152b2616521 box5188_7_gram22_run16_eq (box5188_7_gram22_run24_eq)))

def box5188_7_gram22 : Tree 12 := .close 28 0x21b991b661b5b194b453b192b362b1629652b152b2616521549053205397b194b293b163b453549251925092905291329032432175404230
private theorem box5188_7_gram22_checked : box5188_7_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram22_run (by decide +kernel)

private def box5188_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram21_right.bind (run row5188Orientation.signs 8 0x31203297729572937543724354924321754042955492))).map Grid.toRows)
private def box5188_7_gram23_run0 : Option (Grid 12) := box5188_7_gram23_run0Rows.map Grid.ofRows
private theorem box5188_7_gram23_run0_eq : (box5188_7_gram21_right.bind (run row5188Orientation.signs 8 0x31203297729572937543724354924321754042955492)) = box5188_7_gram23_run0 := by decide +kernel

private def box5188_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram23_run0.bind (run row5188Orientation.signs 3 0x312032977295))).map Grid.toRows)
private def box5188_7_gram23_run8 : Option (Grid 12) := box5188_7_gram23_run8Rows.map Grid.ofRows
private theorem box5188_7_gram23_run8_eq : (box5188_7_gram23_run0.bind (run row5188Orientation.signs 3 0x312032977295)) = box5188_7_gram23_run8 := by decide +kernel

private theorem box5188_7_gram23_run : box5188_7_gram21_right.bind (run row5188Orientation.signs 11 0x31203297729572937543724354924321754042955492) = box5188_7_gram23_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x31203297729572937543724354924321754042955492 box5188_7_gram23_run0_eq (box5188_7_gram23_run8_eq)

def box5188_7_gram23 : Tree 12 := .close 11 0x31203297729572937543724354924321754042955492
private theorem box5188_7_gram23_checked : box5188_7_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram23_run (by decide +kernel)

def box5188_7_gram21 : Tree 12 := .split 72 0x5397b365549240314321754042305397b265549253625062403165214321754042305120549251925062913261326032403165214321423021305120321040314321423021303210519250629132613260324031652143214230403143214230213051203210432142302130321051925062913260324031432121304210321040314321213042103210429390212130 2 9 (44346197587929) box5188_7_gram22 box5188_7_gram23
private theorem box5188_7_gram21_checked : box5188_7_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram21_run box5188_7_gram21_left_eq box5188_7_gram21_right_eq box5188_7_gram22_checked box5188_7_gram23_checked

def box5188_7_gram17 : Tree 12 := .split 1 0x5397 2 3 (81964125010849) box5188_7_gram18 box5188_7_gram21
private theorem box5188_7_gram17_checked : box5188_7_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram17_run box5188_7_gram17_left_eq box5188_7_gram17_right_eq box5188_7_gram18_checked box5188_7_gram21_checked

private theorem box5188_7_gram24_run : box5188_7_gram16_right.bind (run row5188Orientation.signs 0 0x0) = box5188_7_gram16_right :=
  run_from_zero row5188Orientation.signs 0 box5188_7_gram16_right

private def box5188_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram16_right 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5188_7_gram24_left : Option (Grid 12) := box5188_7_gram24_leftRows.map Grid.ofRows
private theorem box5188_7_gram24_left_eq : splitChild? row5188Orientation.signs box5188_7_gram16_right 0 0 2 3 (81964125010849) false = box5188_7_gram24_left := by decide +kernel

private def box5188_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram16_right 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5188_7_gram24_right : Option (Grid 12) := box5188_7_gram24_rightRows.map Grid.ofRows
private theorem box5188_7_gram24_right_eq : splitChild? row5188Orientation.signs box5188_7_gram16_right 0 0 2 3 (81964125010849) true = box5188_7_gram24_right := by decide +kernel

private def box5188_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram24_left.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365536250629652603232616521613021305120506260323261652161305120519421639063506296329132603232612130))).map Grid.toRows)
private def box5188_7_gram25_run0 : Option (Grid 12) := box5188_7_gram25_run0Rows.map Grid.ofRows
private theorem box5188_7_gram25_run0_eq : (box5188_7_gram24_left.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365536250629652603232616521613021305120506260323261652161305120519421639063506296329132603232612130)) = box5188_7_gram25_run0 := by decide +kernel

private def box5188_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run0.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b3655362506296526032326165216130213051205062603232616521613051205194))).map Grid.toRows)
private def box5188_7_gram25_run8 : Option (Grid 12) := box5188_7_gram25_run8Rows.map Grid.ofRows
private theorem box5188_7_gram25_run8_eq : (box5188_7_gram25_run0.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b3655362506296526032326165216130213051205062603232616521613051205194)) = box5188_7_gram25_run8 := by decide +kernel

private def box5188_7_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run8.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b36553625062965260323261652161302130))).map Grid.toRows)
private def box5188_7_gram25_run16 : Option (Grid 12) := box5188_7_gram25_run16Rows.map Grid.ofRows
private theorem box5188_7_gram25_run16_eq : (box5188_7_gram25_run8.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b36553625062965260323261652161302130)) = box5188_7_gram25_run16 := by decide +kernel

private def box5188_7_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run16.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365))).map Grid.toRows)
private def box5188_7_gram25_run24 : Option (Grid 12) := box5188_7_gram25_run24Rows.map Grid.ofRows
private theorem box5188_7_gram25_run24_eq : (box5188_7_gram25_run16.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365)) = box5188_7_gram25_run24 := by decide +kernel

private def box5188_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run24.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032))).map Grid.toRows)
private def box5188_7_gram25_run32 : Option (Grid 12) := box5188_7_gram25_run32Rows.map Grid.ofRows
private theorem box5188_7_gram25_run32_eq : (box5188_7_gram25_run24.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032)) = box5188_7_gram25_run32 := by decide +kernel

private def box5188_7_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run32.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b195))).map Grid.toRows)
private def box5188_7_gram25_run40 : Option (Grid 12) := box5188_7_gram25_run40Rows.map Grid.ofRows
private theorem box5188_7_gram25_run40_eq : (box5188_7_gram25_run32.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b195)) = box5188_7_gram25_run40 := by decide +kernel

private def box5188_7_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run40.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b194516353626521613021305163))).map Grid.toRows)
private def box5188_7_gram25_run48 : Option (Grid 12) := box5188_7_gram25_run48Rows.map Grid.ofRows
private theorem box5188_7_gram25_run48_eq : (box5188_7_gram25_run40.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b194516353626521613021305163)) = box5188_7_gram25_run48 := by decide +kernel

private def box5188_7_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run48.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265))).map Grid.toRows)
private def box5188_7_gram25_run56 : Option (Grid 12) := box5188_7_gram25_run56Rows.map Grid.ofRows
private theorem box5188_7_gram25_run56_eq : (box5188_7_gram25_run48.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265)) = box5188_7_gram25_run56 := by decide +kernel

private def box5188_7_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run56.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b7935163))).map Grid.toRows)
private def box5188_7_gram25_run64 : Option (Grid 12) := box5188_7_gram25_run64Rows.map Grid.ofRows
private theorem box5188_7_gram25_run64_eq : (box5188_7_gram25_run56.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b7935163)) = box5188_7_gram25_run64 := by decide +kernel

private def box5188_7_gram25_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run64.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b79351635362))).map Grid.toRows)
private def box5188_7_gram25_run72 : Option (Grid 12) := box5188_7_gram25_run72Rows.map Grid.ofRows
private theorem box5188_7_gram25_run72_eq : (box5188_7_gram25_run64.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b79351635362)) = box5188_7_gram25_run72 := by decide +kernel

private def box5188_7_gram25_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run72.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b065516353625062))).map Grid.toRows)
private def box5188_7_gram25_run80 : Option (Grid 12) := box5188_7_gram25_run80Rows.map Grid.ofRows
private theorem box5188_7_gram25_run80_eq : (box5188_7_gram25_run72.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194516353626521b470b065516353625062)) = box5188_7_gram25_run80 := by decide +kernel

private def box5188_7_gram25_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram25_run80.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194))).map Grid.toRows)
private def box5188_7_gram25_run88 : Option (Grid 12) := box5188_7_gram25_run88Rows.map Grid.ofRows
private theorem box5188_7_gram25_run88_eq : (box5188_7_gram25_run80.bind (run row5188Orientation.signs 8 0x519491b251b254b1b26151b6b165b194)) = box5188_7_gram25_run88 := by decide +kernel

private theorem box5188_7_gram25_run : box5188_7_gram24_left.bind (run row5188Orientation.signs 96 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365536250629652603232616521613021305120506260323261652161305120519421639063506296329132603232612130) = box5188_7_gram25_run88 :=
  run_from_eq row5188Orientation.signs 8 88 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365536250629652603232616521613021305120506260323261652161305120519421639063506296329132603232612130 box5188_7_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 80 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b3655362506296526032326165216130213051205062603232616521613051205194 box5188_7_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 72 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b36553625062965260323261652161302130 box5188_7_gram25_run16_eq (run_from_eq row5188Orientation.signs 8 64 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365 box5188_7_gram25_run24_eq (run_from_eq row5188Orientation.signs 8 56 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032 box5188_7_gram25_run32_eq (run_from_eq row5188Orientation.signs 8 48 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b195 box5188_7_gram25_run40_eq (run_from_eq row5188Orientation.signs 8 40 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b194516353626521613021305163 box5188_7_gram25_run48_eq (run_from_eq row5188Orientation.signs 8 32 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265 box5188_7_gram25_run56_eq (run_from_eq row5188Orientation.signs 8 24 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b7935163 box5188_7_gram25_run64_eq (run_from_eq row5188Orientation.signs 8 16 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b79351635362 box5188_7_gram25_run72_eq (run_from_eq row5188Orientation.signs 8 8 0x519491b251b254b1b26151b6b165b194516353626521b470b065516353625062 box5188_7_gram25_run80_eq (box5188_7_gram25_run88_eq)))))))))))

def box5188_7_gram25 : Tree 12 := .close 96 0x519491b251b254b1b26151b6b165b194516353626521b470b0655163536250629132b251b0516521b194b7935163536250626521b470b396b365b065b79351635362b06250629652b2516521b365b265b165b19451635362652161302130516350925362326165212130b487b396b1955194b793516353629652963291329032603232616521613021305120b396b365536250629652603232616521613021305120506260323261652161305120519421639063506296329132603232612130
private theorem box5188_7_gram25_checked : box5188_7_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram25_run (by decide +kernel)

private def box5188_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram24_right.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b26590636032962165212130512032105192506260322130))).map Grid.toRows)
private def box5188_7_gram26_run0 : Option (Grid 12) := box5188_7_gram26_run0Rows.map Grid.ofRows
private theorem box5188_7_gram26_run0_eq : (box5188_7_gram24_right.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b26590636032962165212130512032105192506260322130)) = box5188_7_gram26_run0 := by decide +kernel

private def box5188_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run0.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b265906360329621))).map Grid.toRows)
private def box5188_7_gram26_run8 : Option (Grid 12) := box5188_7_gram26_run8Rows.map Grid.ofRows
private theorem box5188_7_gram26_run8_eq : (box5188_7_gram26_run0.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b265906360329621)) = box5188_7_gram26_run8 := by decide +kernel

private def box5188_7_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run8.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b15260324251652121305120421032105392519250629132613290326032))).map Grid.toRows)
private def box5188_7_gram26_run16 : Option (Grid 12) := box5188_7_gram26_run16Rows.map Grid.ofRows
private theorem box5188_7_gram26_run16_eq : (box5188_7_gram26_run8.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b15260324251652121305120421032105392519250629132613290326032)) = box5188_7_gram26_run16 := by decide +kernel

private def box5188_7_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run16.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210))).map Grid.toRows)
private def box5188_7_gram26_run24 : Option (Grid 12) := box5188_7_gram26_run24Rows.map Grid.ofRows
private theorem box5188_7_gram26_run24_eq : (box5188_7_gram26_run16.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210)) = box5188_7_gram26_run24 := by decide +kernel

private def box5188_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run24.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b3655062905242514031652143212130512032105362))).map Grid.toRows)
private def box5188_7_gram26_run32 : Option (Grid 12) := box5188_7_gram26_run32Rows.map Grid.ofRows
private theorem box5188_7_gram26_run32_eq : (box5188_7_gram26_run24.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b3655062905242514031652143212130512032105362)) = box5188_7_gram26_run32 := by decide +kernel

private def box5188_7_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run32.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052))).map Grid.toRows)
private def box5188_7_gram26_run40 : Option (Grid 12) := box5188_7_gram26_run40Rows.map Grid.ofRows
private theorem box5188_7_gram26_run40_eq : (box5188_7_gram26_run32.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052)) = box5188_7_gram26_run40 := by decide +kernel

private def box5188_7_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run40.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b793539251925092536250629132613290326032425140316521))).map Grid.toRows)
private def box5188_7_gram26_run48 : Option (Grid 12) := box5188_7_gram26_run48Rows.map Grid.ofRows
private theorem box5188_7_gram26_run48_eq : (box5188_7_gram26_run40.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b793539251925092536250629132613290326032425140316521)) = box5188_7_gram26_run48 := by decide +kernel

private def box5188_7_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run48.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b7935392519250925362))).map Grid.toRows)
private def box5188_7_gram26_run56 : Option (Grid 12) := box5188_7_gram26_run56Rows.map Grid.ofRows
private theorem box5188_7_gram26_run56_eq : (box5188_7_gram26_run48.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b7935392519250925362)) = box5188_7_gram26_run56 := by decide +kernel

private def box5188_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run56.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365))).map Grid.toRows)
private def box5188_7_gram26_run64 : Option (Grid 12) := box5188_7_gram26_run64Rows.map Grid.ofRows
private theorem box5188_7_gram26_run64_eq : (box5188_7_gram26_run56.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365)) = box5188_7_gram26_run64 := by decide +kernel

private def box5188_7_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run64.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031))).map Grid.toRows)
private def box5188_7_gram26_run72 : Option (Grid 12) := box5188_7_gram26_run72Rows.map Grid.ofRows
private theorem box5188_7_gram26_run72_eq : (box5188_7_gram26_run64.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031)) = box5188_7_gram26_run72 := by decide +kernel

private def box5188_7_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run72.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165))).map Grid.toRows)
private def box5188_7_gram26_run80 : Option (Grid 12) := box5188_7_gram26_run80Rows.map Grid.ofRows
private theorem box5188_7_gram26_run80_eq : (box5188_7_gram26_run72.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165)) = box5188_7_gram26_run80 := by decide +kernel

private def box5188_7_gram26_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run80.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b06250629132))).map Grid.toRows)
private def box5188_7_gram26_run88 : Option (Grid 12) := box5188_7_gram26_run88Rows.map Grid.ofRows
private theorem box5188_7_gram26_run88_eq : (box5188_7_gram26_run80.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b06250629132)) = box5188_7_gram26_run88 := by decide +kernel

private def box5188_7_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run88.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793))).map Grid.toRows)
private def box5188_7_gram26_run96 : Option (Grid 12) := box5188_7_gram26_run96Rows.map Grid.ofRows
private theorem box5188_7_gram26_run96_eq : (box5188_7_gram26_run88.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793)) = box5188_7_gram26_run96 := by decide +kernel

private def box5188_7_gram26_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run96.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b25142514031))).map Grid.toRows)
private def box5188_7_gram26_run104 : Option (Grid 12) := box5188_7_gram26_run104Rows.map Grid.ofRows
private theorem box5188_7_gram26_run104_eq : (box5188_7_gram26_run96.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b25142514031)) = box5188_7_gram26_run104 := by decide +kernel

private def box5188_7_gram26_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run104.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b321))).map Grid.toRows)
private def box5188_7_gram26_run112 : Option (Grid 12) := box5188_7_gram26_run112Rows.map Grid.ofRows
private theorem box5188_7_gram26_run112_eq : (box5188_7_gram26_run104.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b321)) = box5188_7_gram26_run112 := by decide +kernel

private def box5188_7_gram26_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run112.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165))).map Grid.toRows)
private def box5188_7_gram26_run120 : Option (Grid 12) := box5188_7_gram26_run120Rows.map Grid.ofRows
private theorem box5188_7_gram26_run120_eq : (box5188_7_gram26_run112.bind (run row5188Orientation.signs 8 0x51b6b165b194519491b251b2b261b251b47051b6b165)) = box5188_7_gram26_run120 := by decide +kernel

private def box5188_7_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_run120.bind (run row5188Orientation.signs 3 0x51b6b165b194))).map Grid.toRows)
private def box5188_7_gram26_run128 : Option (Grid 12) := box5188_7_gram26_run128Rows.map Grid.ofRows
private theorem box5188_7_gram26_run128_eq : (box5188_7_gram26_run120.bind (run row5188Orientation.signs 3 0x51b6b165b194)) = box5188_7_gram26_run128 := by decide +kernel

private theorem box5188_7_gram26_run : box5188_7_gram24_right.bind (run row5188Orientation.signs 131 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b26590636032962165212130512032105192506260322130) = box5188_7_gram26_run128 :=
  run_from_eq row5188Orientation.signs 8 123 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b26590636032962165212130512032105192506260322130 box5188_7_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 115 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b265906360329621 box5188_7_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 107 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b15260324251652121305120421032105392519250629132613290326032 box5188_7_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 99 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210 box5188_7_gram26_run24_eq (run_from_eq row5188Orientation.signs 8 91 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b3655062905242514031652143212130512032105362 box5188_7_gram26_run32_eq (run_from_eq row5188Orientation.signs 8 83 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052 box5188_7_gram26_run40_eq (run_from_eq row5188Orientation.signs 8 75 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b793539251925092536250629132613290326032425140316521 box5188_7_gram26_run48_eq (run_from_eq row5188Orientation.signs 8 67 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b7935392519250925362 box5188_7_gram26_run56_eq (run_from_eq row5188Orientation.signs 8 59 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365 box5188_7_gram26_run64_eq (run_from_eq row5188Orientation.signs 8 51 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031 box5188_7_gram26_run72_eq (run_from_eq row5188Orientation.signs 8 43 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165 box5188_7_gram26_run80_eq (run_from_eq row5188Orientation.signs 8 35 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b06250629132 box5188_7_gram26_run88_eq (run_from_eq row5188Orientation.signs 8 27 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793 box5188_7_gram26_run96_eq (run_from_eq row5188Orientation.signs 8 19 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b25142514031 box5188_7_gram26_run104_eq (run_from_eq row5188Orientation.signs 8 11 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b321 box5188_7_gram26_run112_eq (run_from_eq row5188Orientation.signs 8 3 0x51b6b165b194519491b251b2b261b251b47051b6b165 box5188_7_gram26_run120_eq (box5188_7_gram26_run128_eq))))))))))))))))

private def box5188_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram26_run128 0 0 2 9 (44346197587929) false).map Grid.toRows)
private def box5188_7_gram26_left : Option (Grid 12) := box5188_7_gram26_leftRows.map Grid.ofRows
private theorem box5188_7_gram26_left_eq : splitChild? row5188Orientation.signs box5188_7_gram26_run128 0 0 2 9 (44346197587929) false = box5188_7_gram26_left := by decide +kernel

private def box5188_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram26_run128 0 0 2 9 (44346197587929) true).map Grid.toRows)
private def box5188_7_gram26_right : Option (Grid 12) := box5188_7_gram26_rightRows.map Grid.ofRows
private theorem box5188_7_gram26_right_eq : splitChild? row5188Orientation.signs box5188_7_gram26_run128 0 0 2 9 (44346197587929) true = box5188_7_gram26_right := by decide +kernel

private def box5188_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_left.bind (run row5188Orientation.signs 8 0x514254b142b1b561b261b451b251652154214230))).map Grid.toRows)
private def box5188_7_gram27_run0 : Option (Grid 12) := box5188_7_gram27_run0Rows.map Grid.ofRows
private theorem box5188_7_gram27_run0_eq : (box5188_7_gram26_left.bind (run row5188Orientation.signs 8 0x514254b142b1b561b261b451b251652154214230)) = box5188_7_gram27_run0 := by decide +kernel

private def box5188_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram27_run0.bind (run row5188Orientation.signs 2 0x514254b1))).map Grid.toRows)
private def box5188_7_gram27_run8 : Option (Grid 12) := box5188_7_gram27_run8Rows.map Grid.ofRows
private theorem box5188_7_gram27_run8_eq : (box5188_7_gram27_run0.bind (run row5188Orientation.signs 2 0x514254b1)) = box5188_7_gram27_run8 := by decide +kernel

private theorem box5188_7_gram27_run : box5188_7_gram26_left.bind (run row5188Orientation.signs 10 0x514254b142b1b561b261b451b251652154214230) = box5188_7_gram27_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x514254b142b1b561b261b451b251652154214230 box5188_7_gram27_run0_eq (box5188_7_gram27_run8_eq)

def box5188_7_gram27 : Tree 12 := .close 10 0x514254b142b1b561b261b451b251652154214230
private theorem box5188_7_gram27_checked : box5188_7_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram27_run (by decide +kernel)

private def box5188_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram26_right.bind (run row5188Orientation.signs 8 0x514254b142b1b561b261b451b251652154214230))).map Grid.toRows)
private def box5188_7_gram28_run0 : Option (Grid 12) := box5188_7_gram28_run0Rows.map Grid.ofRows
private theorem box5188_7_gram28_run0_eq : (box5188_7_gram26_right.bind (run row5188Orientation.signs 8 0x514254b142b1b561b261b451b251652154214230)) = box5188_7_gram28_run0 := by decide +kernel

private def box5188_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram28_run0.bind (run row5188Orientation.signs 2 0x514254b1))).map Grid.toRows)
private def box5188_7_gram28_run8 : Option (Grid 12) := box5188_7_gram28_run8Rows.map Grid.ofRows
private theorem box5188_7_gram28_run8_eq : (box5188_7_gram28_run0.bind (run row5188Orientation.signs 2 0x514254b1)) = box5188_7_gram28_run8 := by decide +kernel

private theorem box5188_7_gram28_run : box5188_7_gram26_right.bind (run row5188Orientation.signs 10 0x514254b142b1b561b261b451b251652154214230) = box5188_7_gram28_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x514254b142b1b561b261b451b251652154214230 box5188_7_gram28_run0_eq (box5188_7_gram28_run8_eq)

def box5188_7_gram28 : Tree 12 := .close 10 0x514254b142b1b561b261b451b251652154214230
private theorem box5188_7_gram28_checked : box5188_7_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram28_run (by decide +kernel)

def box5188_7_gram26 : Tree 12 := .split 131 0x51b6b165b194519491b251b2b261b251b47051b6b165b194b793b362b062b261b2514031b3214321b470b065b194b062b2514251403165214321b470b45042305120b194b793403143215490b4504230b062506291326032b2514031432154904230b265b165b065b194b06250629052b25142514031652143214230213051203210b487b365b265b165b194b79353925192509253625062913261329032603242514031652143214290213051203210b36550629052425140316521432121305120321053625062b152603242516521213051204210321053925192506291326132903260326521213051203210b26590636032962165212130512032105192506260322130 2 9 (44346197587929) box5188_7_gram27 box5188_7_gram28
private theorem box5188_7_gram26_checked : box5188_7_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram26_run box5188_7_gram26_left_eq box5188_7_gram26_right_eq box5188_7_gram27_checked box5188_7_gram28_checked

def box5188_7_gram24 : Tree 12 := .split 0 0x0 2 3 (81964125010849) box5188_7_gram25 box5188_7_gram26
private theorem box5188_7_gram24_checked : box5188_7_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram24_run box5188_7_gram24_left_eq box5188_7_gram24_right_eq box5188_7_gram25_checked box5188_7_gram26_checked

def box5188_7_gram16 : Tree 12 := .split 0 0x0 3 9 (-65645591764565) box5188_7_gram17 box5188_7_gram24
private theorem box5188_7_gram16_checked : box5188_7_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram16_run box5188_7_gram16_left_eq box5188_7_gram16_right_eq box5188_7_gram17_checked box5188_7_gram24_checked

private def box5188_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram15_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295))).map Grid.toRows)
private def box5188_7_gram29_run0 : Option (Grid 12) := box5188_7_gram29_run0Rows.map Grid.ofRows
private theorem box5188_7_gram29_run0_eq : (box5188_7_gram15_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295)) = box5188_7_gram29_run0 := by decide +kernel

private theorem box5188_7_gram29_run : box5188_7_gram15_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295) = box5188_7_gram29_run0 :=
  box5188_7_gram29_run0_eq

private def box5188_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram29_run0 0 0 3 9 (-65645591764565) false).map Grid.toRows)
private def box5188_7_gram29_left : Option (Grid 12) := box5188_7_gram29_leftRows.map Grid.ofRows
private theorem box5188_7_gram29_left_eq : splitChild? row5188Orientation.signs box5188_7_gram29_run0 0 0 3 9 (-65645591764565) false = box5188_7_gram29_left := by decide +kernel

private def box5188_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram29_run0 0 0 3 9 (-65645591764565) true).map Grid.toRows)
private def box5188_7_gram29_right : Option (Grid 12) := box5188_7_gram29_rightRows.map Grid.ofRows
private theorem box5188_7_gram29_right_eq : splitChild? row5188Orientation.signs box5188_7_gram29_run0 0 0 3 9 (-65645591764565) true = box5188_7_gram29_right := by decide +kernel

private def box5188_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram29_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_7_gram30_run0 : Option (Grid 12) := box5188_7_gram30_run0Rows.map Grid.ofRows
private theorem box5188_7_gram30_run0_eq : (box5188_7_gram29_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_7_gram30_run0 := by decide +kernel

private theorem box5188_7_gram30_run : box5188_7_gram29_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_7_gram30_run0 :=
  box5188_7_gram30_run0_eq

private def box5188_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram30_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5188_7_gram30_left : Option (Grid 12) := box5188_7_gram30_leftRows.map Grid.ofRows
private theorem box5188_7_gram30_left_eq : splitChild? row5188Orientation.signs box5188_7_gram30_run0 0 0 2 3 (81964125010849) false = box5188_7_gram30_left := by decide +kernel

private def box5188_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram30_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5188_7_gram30_right : Option (Grid 12) := box5188_7_gram30_rightRows.map Grid.ofRows
private theorem box5188_7_gram30_right_eq : splitChild? row5188Orientation.signs box5188_7_gram30_run0 0 0 2 3 (81964125010849) true = box5188_7_gram30_right := by decide +kernel

private def box5188_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram30_left.bind (run row5188Orientation.signs 8 0x925353929372536253973297729572937540549250626032403143214270724340314321421021634031432172302130))).map Grid.toRows)
private def box5188_7_gram31_run0 : Option (Grid 12) := box5188_7_gram31_run0Rows.map Grid.ofRows
private theorem box5188_7_gram31_run0_eq : (box5188_7_gram30_left.bind (run row5188Orientation.signs 8 0x925353929372536253973297729572937540549250626032403143214270724340314321421021634031432172302130)) = box5188_7_gram31_run0 := by decide +kernel

private def box5188_7_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram31_run0.bind (run row5188Orientation.signs 8 0x9253539293725362539732977295729375405492506260324031432142707243))).map Grid.toRows)
private def box5188_7_gram31_run8 : Option (Grid 12) := box5188_7_gram31_run8Rows.map Grid.ofRows
private theorem box5188_7_gram31_run8_eq : (box5188_7_gram31_run0.bind (run row5188Orientation.signs 8 0x9253539293725362539732977295729375405492506260324031432142707243)) = box5188_7_gram31_run8 := by decide +kernel

private def box5188_7_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram31_run8.bind (run row5188Orientation.signs 8 0x92535392937253625397329772957293))).map Grid.toRows)
private def box5188_7_gram31_run16 : Option (Grid 12) := box5188_7_gram31_run16Rows.map Grid.ofRows
private theorem box5188_7_gram31_run16_eq : (box5188_7_gram31_run8.bind (run row5188Orientation.signs 8 0x92535392937253625397329772957293)) = box5188_7_gram31_run16 := by decide +kernel

private theorem box5188_7_gram31_run : box5188_7_gram30_left.bind (run row5188Orientation.signs 24 0x925353929372536253973297729572937540549250626032403143214270724340314321421021634031432172302130) = box5188_7_gram31_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x925353929372536253973297729572937540549250626032403143214270724340314321421021634031432172302130 box5188_7_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x9253539293725362539732977295729375405492506260324031432142707243 box5188_7_gram31_run8_eq (box5188_7_gram31_run16_eq))

def box5188_7_gram31 : Tree 12 := .close 24 0x925353929372536253973297729572937540549250626032403143214270724340314321421021634031432172302130
private theorem box5188_7_gram31_checked : box5188_7_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram31_run (by decide +kernel)

private def box5188_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram30_right.bind (run row5188Orientation.signs 8 0x93729352532032105397729572937543724350435492536250626032403240314321423021303210403143212130421032102130))).map Grid.toRows)
private def box5188_7_gram32_run0 : Option (Grid 12) := box5188_7_gram32_run0Rows.map Grid.ofRows
private theorem box5188_7_gram32_run0_eq : (box5188_7_gram30_right.bind (run row5188Orientation.signs 8 0x93729352532032105397729572937543724350435492536250626032403240314321423021303210403143212130421032102130)) = box5188_7_gram32_run0 := by decide +kernel

private def box5188_7_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram32_run0.bind (run row5188Orientation.signs 8 0x937293525320321053977295729375437243504354925362506260324032403143214230))).map Grid.toRows)
private def box5188_7_gram32_run8 : Option (Grid 12) := box5188_7_gram32_run8Rows.map Grid.ofRows
private theorem box5188_7_gram32_run8_eq : (box5188_7_gram32_run0.bind (run row5188Orientation.signs 8 0x937293525320321053977295729375437243504354925362506260324032403143214230)) = box5188_7_gram32_run8 := by decide +kernel

private def box5188_7_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram32_run8.bind (run row5188Orientation.signs 8 0x9372935253203210539772957293754372435043))).map Grid.toRows)
private def box5188_7_gram32_run16 : Option (Grid 12) := box5188_7_gram32_run16Rows.map Grid.ofRows
private theorem box5188_7_gram32_run16_eq : (box5188_7_gram32_run8.bind (run row5188Orientation.signs 8 0x9372935253203210539772957293754372435043)) = box5188_7_gram32_run16 := by decide +kernel

private def box5188_7_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram32_run16.bind (run row5188Orientation.signs 2 0x93729352))).map Grid.toRows)
private def box5188_7_gram32_run24 : Option (Grid 12) := box5188_7_gram32_run24Rows.map Grid.ofRows
private theorem box5188_7_gram32_run24_eq : (box5188_7_gram32_run16.bind (run row5188Orientation.signs 2 0x93729352)) = box5188_7_gram32_run24 := by decide +kernel

private theorem box5188_7_gram32_run : box5188_7_gram30_right.bind (run row5188Orientation.signs 26 0x93729352532032105397729572937543724350435492536250626032403240314321423021303210403143212130421032102130) = box5188_7_gram32_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x93729352532032105397729572937543724350435492536250626032403240314321423021303210403143212130421032102130 box5188_7_gram32_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x937293525320321053977295729375437243504354925362506260324032403143214230 box5188_7_gram32_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x9372935253203210539772957293754372435043 box5188_7_gram32_run16_eq (box5188_7_gram32_run24_eq)))

def box5188_7_gram32 : Tree 12 := .close 26 0x93729352532032105397729572937543724350435492536250626032403240314321423021303210403143212130421032102130
private theorem box5188_7_gram32_checked : box5188_7_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram32_run (by decide +kernel)

def box5188_7_gram30 : Tree 12 := .split 1 0x5397 2 3 (81964125010849) box5188_7_gram31 box5188_7_gram32
private theorem box5188_7_gram30_checked : box5188_7_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram30_run box5188_7_gram30_left_eq box5188_7_gram30_right_eq box5188_7_gram31_checked box5188_7_gram32_checked

private def box5188_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram29_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_7_gram33_run0 : Option (Grid 12) := box5188_7_gram33_run0Rows.map Grid.ofRows
private theorem box5188_7_gram33_run0_eq : (box5188_7_gram29_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_7_gram33_run0 := by decide +kernel

private theorem box5188_7_gram33_run : box5188_7_gram29_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_7_gram33_run0 :=
  box5188_7_gram33_run0_eq

private def box5188_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram33_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5188_7_gram33_left : Option (Grid 12) := box5188_7_gram33_leftRows.map Grid.ofRows
private theorem box5188_7_gram33_left_eq : splitChild? row5188Orientation.signs box5188_7_gram33_run0 0 0 2 3 (81964125010849) false = box5188_7_gram33_left := by decide +kernel

private def box5188_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram33_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5188_7_gram33_right : Option (Grid 12) := box5188_7_gram33_rightRows.map Grid.ofRows
private theorem box5188_7_gram33_right_eq : splitChild? row5188Orientation.signs box5188_7_gram33_run0 0 0 2 3 (81964125010849) true = box5188_7_gram33_right := by decide +kernel

private def box5188_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram33_left.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b495729575945493516372435492539253625062403165214321512051944293216350629132603243212130))).map Grid.toRows)
private def box5188_7_gram34_run0 : Option (Grid 12) := box5188_7_gram34_run0Rows.map Grid.ofRows
private theorem box5188_7_gram34_run0_eq : (box5188_7_gram33_left.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b495729575945493516372435492539253625062403165214321512051944293216350629132603243212130)) = box5188_7_gram34_run0 := by decide +kernel

private def box5188_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram34_run0.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b4957295759454935163724354925392536250624031652143215120))).map Grid.toRows)
private def box5188_7_gram34_run8 : Option (Grid 12) := box5188_7_gram34_run8Rows.map Grid.ofRows
private theorem box5188_7_gram34_run8_eq : (box5188_7_gram34_run0.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b4957295759454935163724354925392536250624031652143215120)) = box5188_7_gram34_run8 := by decide +kernel

private def box5188_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram34_run8.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b49572957594549351637243))).map Grid.toRows)
private def box5188_7_gram34_run16 : Option (Grid 12) := box5188_7_gram34_run16Rows.map Grid.ofRows
private theorem box5188_7_gram34_run16_eq : (box5188_7_gram34_run8.bind (run row5188Orientation.signs 8 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b49572957594549351637243)) = box5188_7_gram34_run16 := by decide +kernel

private def box5188_7_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram34_run16.bind (run row5188Orientation.signs 8 0x51b661b5b195b1949174517475925192917271425142743271323261652143214270))).map Grid.toRows)
private def box5188_7_gram34_run24 : Option (Grid 12) := box5188_7_gram34_run24Rows.map Grid.ofRows
private theorem box5188_7_gram34_run24_eq : (box5188_7_gram34_run16.bind (run row5188Orientation.signs 8 0x51b661b5b195b1949174517475925192917271425142743271323261652143214270)) = box5188_7_gram34_run24 := by decide +kernel

private def box5188_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram34_run24.bind (run row5188Orientation.signs 8 0x51b661b5b195b19491745174759251929172))).map Grid.toRows)
private def box5188_7_gram34_run32 : Option (Grid 12) := box5188_7_gram34_run32Rows.map Grid.ofRows
private theorem box5188_7_gram34_run32_eq : (box5188_7_gram34_run24.bind (run row5188Orientation.signs 8 0x51b661b5b195b19491745174759251929172)) = box5188_7_gram34_run32 := by decide +kernel

private def box5188_7_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram34_run32.bind (run row5188Orientation.signs 1 0x51b6))).map Grid.toRows)
private def box5188_7_gram34_run40 : Option (Grid 12) := box5188_7_gram34_run40Rows.map Grid.ofRows
private theorem box5188_7_gram34_run40_eq : (box5188_7_gram34_run32.bind (run row5188Orientation.signs 1 0x51b6)) = box5188_7_gram34_run40 := by decide +kernel

private theorem box5188_7_gram34_run : box5188_7_gram33_left.bind (run row5188Orientation.signs 41 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b495729575945493516372435492539253625062403165214321512051944293216350629132603243212130) = box5188_7_gram34_run40 :=
  run_from_eq row5188Orientation.signs 8 33 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b495729575945493516372435492539253625062403165214321512051944293216350629132603243212130 box5188_7_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 25 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b4957295759454935163724354925392536250624031652143215120 box5188_7_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 17 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b49572957594549351637243 box5188_7_gram34_run16_eq (run_from_eq row5188Orientation.signs 8 9 0x51b661b5b195b1949174517475925192917271425142743271323261652143214270 box5188_7_gram34_run24_eq (run_from_eq row5188Orientation.signs 8 1 0x51b661b5b195b19491745174759251929172 box5188_7_gram34_run32_eq (box5188_7_gram34_run40_eq)))))

def box5188_7_gram34 : Tree 12 := .close 41 0x51b661b5b195b194917451747592519291727142514274327132326165214321427075406130b495729575945493516372435492539253625062403165214321512051944293216350629132603243212130
private theorem box5188_7_gram34_checked : box5188_7_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram34_run (by decide +kernel)

private def box5188_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram33_right.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b19451947243536250629132603240316521432121305120421032105194506291322130))).map Grid.toRows)
private def box5188_7_gram35_run0 : Option (Grid 12) := box5188_7_gram35_run0Rows.map Grid.ofRows
private theorem box5188_7_gram35_run0_eq : (box5188_7_gram33_right.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b19451947243536250629132603240316521432121305120421032105194506291322130)) = box5188_7_gram35_run0 := by decide +kernel

private def box5188_7_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram35_run0.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b194519472435362506291326032403165214321))).map Grid.toRows)
private def box5188_7_gram35_run8 : Option (Grid 12) := box5188_7_gram35_run8Rows.map Grid.ofRows
private theorem box5188_7_gram35_run8_eq : (box5188_7_gram35_run0.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b194519472435362506291326032403165214321)) = box5188_7_gram35_run8 := by decide +kernel

private def box5188_7_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram35_run8.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b1945194))).map Grid.toRows)
private def box5188_7_gram35_run16 : Option (Grid 12) := box5188_7_gram35_run16Rows.map Grid.ofRows
private theorem box5188_7_gram35_run16_eq : (box5188_7_gram35_run8.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b1945194)) = box5188_7_gram35_run16 := by decide +kernel

private def box5188_7_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram35_run16.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521))).map Grid.toRows)
private def box5188_7_gram35_run24 : Option (Grid 12) := box5188_7_gram35_run24Rows.map Grid.ofRows
private theorem box5188_7_gram35_run24_eq : (box5188_7_gram35_run16.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521)) = box5188_7_gram35_run24 := by decide +kernel

private def box5188_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram35_run24.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b36553745074))).map Grid.toRows)
private def box5188_7_gram35_run32 : Option (Grid 12) := box5188_7_gram35_run32Rows.map Grid.ofRows
private theorem box5188_7_gram35_run32_eq : (box5188_7_gram35_run24.bind (run row5188Orientation.signs 8 0xb1655174b154b493514265327132513253203210b4957295b36553745074)) = box5188_7_gram35_run32 := by decide +kernel

private def box5188_7_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram35_run32.bind (run row5188Orientation.signs 7 0xb1655174b154b493514265327132))).map Grid.toRows)
private def box5188_7_gram35_run40 : Option (Grid 12) := box5188_7_gram35_run40Rows.map Grid.ofRows
private theorem box5188_7_gram35_run40_eq : (box5188_7_gram35_run32.bind (run row5188Orientation.signs 7 0xb1655174b154b493514265327132)) = box5188_7_gram35_run40 := by decide +kernel

private theorem box5188_7_gram35_run : box5188_7_gram33_right.bind (run row5188Orientation.signs 47 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b19451947243536250629132603240316521432121305120421032105194506291322130) = box5188_7_gram35_run40 :=
  run_from_eq row5188Orientation.signs 8 39 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b19451947243536250629132603240316521432121305120421032105194506291322130 box5188_7_gram35_run0_eq (run_from_eq row5188Orientation.signs 8 31 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b194519472435362506291326032403165214321 box5188_7_gram35_run8_eq (run_from_eq row5188Orientation.signs 8 23 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b1945194 box5188_7_gram35_run16_eq (run_from_eq row5188Orientation.signs 8 15 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521 box5188_7_gram35_run24_eq (run_from_eq row5188Orientation.signs 8 7 0xb1655174b154b493514265327132513253203210b4957295b36553745074 box5188_7_gram35_run32_eq (box5188_7_gram35_run40_eq)))))

def box5188_7_gram35 : Tree 12 := .close 47 0xb1655174b154b493514265327132513253203210b4957295b3655374507454937543724354925392403240317521652143214230213051203210b19451947243536250629132603240316521432121305120421032105194506291322130
private theorem box5188_7_gram35_checked : box5188_7_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram35_run (by decide +kernel)

def box5188_7_gram33 : Tree 12 := .split 1 0x5397 2 3 (81964125010849) box5188_7_gram34 box5188_7_gram35
private theorem box5188_7_gram33_checked : box5188_7_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram33_run box5188_7_gram33_left_eq box5188_7_gram33_right_eq box5188_7_gram34_checked box5188_7_gram35_checked

def box5188_7_gram29 : Tree 12 := .split 6 0x421040314321421072954295 3 9 (-65645591764565) box5188_7_gram30 box5188_7_gram33
private theorem box5188_7_gram29_checked : box5188_7_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram29_run box5188_7_gram29_left_eq box5188_7_gram29_right_eq box5188_7_gram30_checked box5188_7_gram33_checked

def box5188_7_gram15 : Tree 12 := .split 0 0x0 2 9 (67545793703079) box5188_7_gram16 box5188_7_gram29
theorem box5188_7_gram15_checked : box5188_7_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram15_run box5188_7_gram15_left_eq box5188_7_gram15_right_eq box5188_7_gram16_checked box5188_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

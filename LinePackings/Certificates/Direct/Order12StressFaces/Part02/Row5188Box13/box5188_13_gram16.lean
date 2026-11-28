module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

/-! # Gram checks for row 5188 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_13_gram16_run : box5188_13_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram15_left

private def box5188_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram15_left 0 0 3 9 (-68988426005261) false).map Grid.toRows)
private def box5188_13_gram16_left : Option (Grid 12) := box5188_13_gram16_leftRows.map Grid.ofRows
private theorem box5188_13_gram16_left_eq : splitChild? row5188Orientation.signs box5188_13_gram15_left 0 0 3 9 (-68988426005261) false = box5188_13_gram16_left := by decide +kernel

private def box5188_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram15_left 0 0 3 9 (-68988426005261) true).map Grid.toRows)
private def box5188_13_gram16_right : Option (Grid 12) := box5188_13_gram16_rightRows.map Grid.ofRows
private theorem box5188_13_gram16_right_eq : splitChild? row5188Orientation.signs box5188_13_gram15_left 0 0 3 9 (-68988426005261) true = box5188_13_gram16_right := by decide +kernel

private def box5188_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_13_gram17_run0 : Option (Grid 12) := box5188_13_gram17_run0Rows.map Grid.ofRows
private theorem box5188_13_gram17_run0_eq : (box5188_13_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_13_gram17_run0 := by decide +kernel

private theorem box5188_13_gram17_run : box5188_13_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_13_gram17_run0 :=
  box5188_13_gram17_run0_eq

private def box5188_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram17_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5188_13_gram17_left : Option (Grid 12) := box5188_13_gram17_leftRows.map Grid.ofRows
private theorem box5188_13_gram17_left_eq : splitChild? row5188Orientation.signs box5188_13_gram17_run0 0 0 2 3 (86627610992118) false = box5188_13_gram17_left := by decide +kernel

private def box5188_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram17_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5188_13_gram17_right : Option (Grid 12) := box5188_13_gram17_rightRows.map Grid.ofRows
private theorem box5188_13_gram17_right_eq : splitChild? row5188Orientation.signs box5188_13_gram17_run0 0 0 2 3 (86627610992118) true = box5188_13_gram17_right := by decide +kernel

private def box5188_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram17_left.bind (run row5188Orientation.signs 8 0x21305362326165216130213051205062603232616521613051202163906351925062963291326032326172302130))).map Grid.toRows)
private def box5188_13_gram18_run0 : Option (Grid 12) := box5188_13_gram18_run0Rows.map Grid.ofRows
private theorem box5188_13_gram18_run0_eq : (box5188_13_gram17_left.bind (run row5188Orientation.signs 8 0x21305362326165216130213051205062603232616521613051202163906351925062963291326032326172302130)) = box5188_13_gram18_run0 := by decide +kernel

private def box5188_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram18_run0.bind (run row5188Orientation.signs 8 0x213053623261652161302130512050626032326165216130512021639063))).map Grid.toRows)
private def box5188_13_gram18_run8 : Option (Grid 12) := box5188_13_gram18_run8Rows.map Grid.ofRows
private theorem box5188_13_gram18_run8_eq : (box5188_13_gram18_run0.bind (run row5188Orientation.signs 8 0x213053623261652161302130512050626032326165216130512021639063)) = box5188_13_gram18_run8 := by decide +kernel

private def box5188_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram18_run8.bind (run row5188Orientation.signs 7 0x2130536232616521613021305120))).map Grid.toRows)
private def box5188_13_gram18_run16 : Option (Grid 12) := box5188_13_gram18_run16Rows.map Grid.ofRows
private theorem box5188_13_gram18_run16_eq : (box5188_13_gram18_run8.bind (run row5188Orientation.signs 7 0x2130536232616521613021305120)) = box5188_13_gram18_run16 := by decide +kernel

private theorem box5188_13_gram18_run : box5188_13_gram17_left.bind (run row5188Orientation.signs 23 0x21305362326165216130213051205062603232616521613051202163906351925062963291326032326172302130) = box5188_13_gram18_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x21305362326165216130213051205062603232616521613051202163906351925062963291326032326172302130 box5188_13_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x213053623261652161302130512050626032326165216130512021639063 box5188_13_gram18_run8_eq (box5188_13_gram18_run16_eq))

private def box5188_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram18_run16 0 0 2 9 (49564264991083) false).map Grid.toRows)
private def box5188_13_gram18_left : Option (Grid 12) := box5188_13_gram18_leftRows.map Grid.ofRows
private theorem box5188_13_gram18_left_eq : splitChild? row5188Orientation.signs box5188_13_gram18_run16 0 0 2 9 (49564264991083) false = box5188_13_gram18_left := by decide +kernel

private def box5188_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram18_run16 0 0 2 9 (49564264991083) true).map Grid.toRows)
private def box5188_13_gram18_right : Option (Grid 12) := box5188_13_gram18_rightRows.map Grid.ofRows
private theorem box5188_13_gram18_right_eq : splitChild? row5188Orientation.signs box5188_13_gram18_run16 0 0 2 9 (49564264991083) true = box5188_13_gram18_right := by decide +kernel

private def box5188_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram18_left.bind (run row5188Orientation.signs 8 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b39650629621652172955192509291329032))).map Grid.toRows)
private def box5188_13_gram19_run0 : Option (Grid 12) := box5188_13_gram19_run0Rows.map Grid.ofRows
private theorem box5188_13_gram19_run0_eq : (box5188_13_gram18_left.bind (run row5188Orientation.signs 8 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b39650629621652172955192509291329032)) = box5188_13_gram19_run0 := by decide +kernel

private def box5188_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram19_run0.bind (run row5188Orientation.signs 8 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b396))).map Grid.toRows)
private def box5188_13_gram19_run8 : Option (Grid 12) := box5188_13_gram19_run8Rows.map Grid.ofRows
private theorem box5188_13_gram19_run8_eq : (box5188_13_gram19_run0.bind (run row5188Orientation.signs 8 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b396)) = box5188_13_gram19_run8 := by decide +kernel

private def box5188_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram19_run8.bind (run row5188Orientation.signs 8 0xb3656521516353626521516353626521516353626521516353626521))).map Grid.toRows)
private def box5188_13_gram19_run16 : Option (Grid 12) := box5188_13_gram19_run16Rows.map Grid.ofRows
private theorem box5188_13_gram19_run16_eq : (box5188_13_gram19_run8.bind (run row5188Orientation.signs 8 0xb3656521516353626521516353626521516353626521516353626521)) = box5188_13_gram19_run16 := by decide +kernel

private def box5188_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram19_run16.bind (run row5188Orientation.signs 6 0xb36565215163536265215163))).map Grid.toRows)
private def box5188_13_gram19_run24 : Option (Grid 12) := box5188_13_gram19_run24Rows.map Grid.ofRows
private theorem box5188_13_gram19_run24_eq : (box5188_13_gram19_run16.bind (run row5188Orientation.signs 6 0xb36565215163536265215163)) = box5188_13_gram19_run24 := by decide +kernel

private theorem box5188_13_gram19_run : box5188_13_gram18_left.bind (run row5188Orientation.signs 30 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b39650629621652172955192509291329032) = box5188_13_gram19_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b39650629621652172955192509291329032 box5188_13_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 14 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b396 box5188_13_gram19_run8_eq (run_from_eq row5188Orientation.signs 8 6 0xb3656521516353626521516353626521516353626521516353626521 box5188_13_gram19_run16_eq (box5188_13_gram19_run24_eq)))

private def box5188_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram19_run24 0 0 3 9 (-89641492956728) false).map Grid.toRows)
private def box5188_13_gram19_left : Option (Grid 12) := box5188_13_gram19_leftRows.map Grid.ofRows
private theorem box5188_13_gram19_left_eq : splitChild? row5188Orientation.signs box5188_13_gram19_run24 0 0 3 9 (-89641492956728) false = box5188_13_gram19_left := by decide +kernel

private def box5188_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram19_run24 0 0 3 9 (-89641492956728) true).map Grid.toRows)
private def box5188_13_gram19_right : Option (Grid 12) := box5188_13_gram19_rightRows.map Grid.ofRows
private theorem box5188_13_gram19_right_eq : splitChild? row5188Orientation.signs box5188_13_gram19_run24 0 0 3 9 (-89641492956728) true = box5188_13_gram19_right := by decide +kernel

private def box5188_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram19_left.bind (run row5188Orientation.signs 6 0x615251326530539775217293))).map Grid.toRows)
private def box5188_13_gram20_run0 : Option (Grid 12) := box5188_13_gram20_run0Rows.map Grid.ofRows
private theorem box5188_13_gram20_run0_eq : (box5188_13_gram19_left.bind (run row5188Orientation.signs 6 0x615251326530539775217293)) = box5188_13_gram20_run0 := by decide +kernel

private theorem box5188_13_gram20_run : box5188_13_gram19_left.bind (run row5188Orientation.signs 6 0x615251326530539775217293) = box5188_13_gram20_run0 :=
  box5188_13_gram20_run0_eq

def box5188_13_gram20 : Tree 12 := .close 6 0x615251326530539775217293
private theorem box5188_13_gram20_checked : box5188_13_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram20_run (by decide +kernel)

private def box5188_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram19_right.bind (run row5188Orientation.signs 8 0xb192b162b291b261b162b152b265b194b29351929132))).map Grid.toRows)
private def box5188_13_gram21_run0 : Option (Grid 12) := box5188_13_gram21_run0Rows.map Grid.ofRows
private theorem box5188_13_gram21_run0_eq : (box5188_13_gram19_right.bind (run row5188Orientation.signs 8 0xb192b162b291b261b162b152b265b194b29351929132)) = box5188_13_gram21_run0 := by decide +kernel

private def box5188_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram21_run0.bind (run row5188Orientation.signs 3 0xb192b162b291))).map Grid.toRows)
private def box5188_13_gram21_run8 : Option (Grid 12) := box5188_13_gram21_run8Rows.map Grid.ofRows
private theorem box5188_13_gram21_run8_eq : (box5188_13_gram21_run0.bind (run row5188Orientation.signs 3 0xb192b162b291)) = box5188_13_gram21_run8 := by decide +kernel

private theorem box5188_13_gram21_run : box5188_13_gram19_right.bind (run row5188Orientation.signs 11 0xb192b162b291b261b162b152b265b194b29351929132) = box5188_13_gram21_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0xb192b162b291b261b162b152b265b194b29351929132 box5188_13_gram21_run0_eq (box5188_13_gram21_run8_eq)

def box5188_13_gram21 : Tree 12 := .close 11 0xb192b162b291b261b162b152b265b194b29351929132
private theorem box5188_13_gram21_checked : box5188_13_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram21_run (by decide +kernel)

def box5188_13_gram19 : Tree 12 := .split 30 0xb36565215163536265215163536265215163536265215163536265215120506265215120506265215120b39650629621652172955192509291329032 3 9 (-89641492956728) box5188_13_gram20 box5188_13_gram21
private theorem box5188_13_gram19_checked : box5188_13_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram19_run box5188_13_gram19_left_eq box5188_13_gram19_right_eq box5188_13_gram20_checked box5188_13_gram21_checked

private def box5188_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram18_right.bind (run row5188Orientation.signs 8 0x3297729572937563726393527621539732977295756376216521539772957521713251325397729575215192713251327295769351635392519296329132))).map Grid.toRows)
private def box5188_13_gram22_run0 : Option (Grid 12) := box5188_13_gram22_run0Rows.map Grid.ofRows
private theorem box5188_13_gram22_run0_eq : (box5188_13_gram18_right.bind (run row5188Orientation.signs 8 0x3297729572937563726393527621539732977295756376216521539772957521713251325397729575215192713251327295769351635392519296329132)) = box5188_13_gram22_run0 := by decide +kernel

private def box5188_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram22_run0.bind (run row5188Orientation.signs 8 0x32977295729375637263935276215397329772957563762165215397729575217132513253977295752151927132))).map Grid.toRows)
private def box5188_13_gram22_run8 : Option (Grid 12) := box5188_13_gram22_run8Rows.map Grid.ofRows
private theorem box5188_13_gram22_run8_eq : (box5188_13_gram22_run0.bind (run row5188Orientation.signs 8 0x32977295729375637263935276215397329772957563762165215397729575217132513253977295752151927132)) = box5188_13_gram22_run8 := by decide +kernel

private def box5188_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram22_run8.bind (run row5188Orientation.signs 8 0x329772957293756372639352762153973297729575637621652153977295))).map Grid.toRows)
private def box5188_13_gram22_run16 : Option (Grid 12) := box5188_13_gram22_run16Rows.map Grid.ofRows
private theorem box5188_13_gram22_run16_eq : (box5188_13_gram22_run8.bind (run row5188Orientation.signs 8 0x329772957293756372639352762153973297729575637621652153977295)) = box5188_13_gram22_run16 := by decide +kernel

private def box5188_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram22_run16.bind (run row5188Orientation.signs 7 0x3297729572937563726393527621))).map Grid.toRows)
private def box5188_13_gram22_run24 : Option (Grid 12) := box5188_13_gram22_run24Rows.map Grid.ofRows
private theorem box5188_13_gram22_run24_eq : (box5188_13_gram22_run16.bind (run row5188Orientation.signs 7 0x3297729572937563726393527621)) = box5188_13_gram22_run24 := by decide +kernel

private theorem box5188_13_gram22_run : box5188_13_gram18_right.bind (run row5188Orientation.signs 31 0x3297729572937563726393527621539732977295756376216521539772957521713251325397729575215192713251327295769351635392519296329132) = box5188_13_gram22_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x3297729572937563726393527621539732977295756376216521539772957521713251325397729575215192713251327295769351635392519296329132 box5188_13_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x32977295729375637263935276215397329772957563762165215397729575217132513253977295752151927132 box5188_13_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x329772957293756372639352762153973297729575637621652153977295 box5188_13_gram22_run16_eq (box5188_13_gram22_run24_eq)))

def box5188_13_gram22 : Tree 12 := .close 31 0x3297729572937563726393527621539732977295756376216521539772957521713251325397729575215192713251327295769351635392519296329132
private theorem box5188_13_gram22_checked : box5188_13_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram22_run (by decide +kernel)

def box5188_13_gram18 : Tree 12 := .split 23 0x21305362326165216130213051205062603232616521613051202163906351925062963291326032326172302130 2 9 (49564264991083) box5188_13_gram19 box5188_13_gram22
private theorem box5188_13_gram18_checked : box5188_13_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram18_run box5188_13_gram18_left_eq box5188_13_gram18_right_eq box5188_13_gram19_checked box5188_13_gram22_checked

private def box5188_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram17_right.bind (run row5188Orientation.signs 8 0x5362403165214321423021305120321050626132603221303210652143214230213051204210321040314321213042103210429390635192506260322130))).map Grid.toRows)
private def box5188_13_gram23_run0 : Option (Grid 12) := box5188_13_gram23_run0Rows.map Grid.ofRows
private theorem box5188_13_gram23_run0_eq : (box5188_13_gram17_right.bind (run row5188Orientation.signs 8 0x5362403165214321423021305120321050626132603221303210652143214230213051204210321040314321213042103210429390635192506260322130)) = box5188_13_gram23_run0 := by decide +kernel

private def box5188_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram23_run0.bind (run row5188Orientation.signs 8 0x53624031652143214230213051203210506261326032213032106521432142302130512042103210403143212130))).map Grid.toRows)
private def box5188_13_gram23_run8 : Option (Grid 12) := box5188_13_gram23_run8Rows.map Grid.ofRows
private theorem box5188_13_gram23_run8_eq : (box5188_13_gram23_run0.bind (run row5188Orientation.signs 8 0x53624031652143214230213051203210506261326032213032106521432142302130512042103210403143212130)) = box5188_13_gram23_run8 := by decide +kernel

private def box5188_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram23_run8.bind (run row5188Orientation.signs 8 0x536240316521432142302130512032105062613260322130321065214321))).map Grid.toRows)
private def box5188_13_gram23_run16 : Option (Grid 12) := box5188_13_gram23_run16Rows.map Grid.ofRows
private theorem box5188_13_gram23_run16_eq : (box5188_13_gram23_run8.bind (run row5188Orientation.signs 8 0x536240316521432142302130512032105062613260322130321065214321)) = box5188_13_gram23_run16 := by decide +kernel

private def box5188_13_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram23_run16.bind (run row5188Orientation.signs 7 0x5362403165214321423021305120))).map Grid.toRows)
private def box5188_13_gram23_run24 : Option (Grid 12) := box5188_13_gram23_run24Rows.map Grid.ofRows
private theorem box5188_13_gram23_run24_eq : (box5188_13_gram23_run16.bind (run row5188Orientation.signs 7 0x5362403165214321423021305120)) = box5188_13_gram23_run24 := by decide +kernel

private theorem box5188_13_gram23_run : box5188_13_gram17_right.bind (run row5188Orientation.signs 31 0x5362403165214321423021305120321050626132603221303210652143214230213051204210321040314321213042103210429390635192506260322130) = box5188_13_gram23_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x5362403165214321423021305120321050626132603221303210652143214230213051204210321040314321213042103210429390635192506260322130 box5188_13_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x53624031652143214230213051203210506261326032213032106521432142302130512042103210403143212130 box5188_13_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x536240316521432142302130512032105062613260322130321065214321 box5188_13_gram23_run16_eq (box5188_13_gram23_run24_eq)))

private def box5188_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram23_run24 0 0 2 9 (49564264991083) false).map Grid.toRows)
private def box5188_13_gram23_left : Option (Grid 12) := box5188_13_gram23_leftRows.map Grid.ofRows
private theorem box5188_13_gram23_left_eq : splitChild? row5188Orientation.signs box5188_13_gram23_run24 0 0 2 9 (49564264991083) false = box5188_13_gram23_left := by decide +kernel

private def box5188_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram23_run24 0 0 2 9 (49564264991083) true).map Grid.toRows)
private def box5188_13_gram23_right : Option (Grid 12) := box5188_13_gram23_rightRows.map Grid.ofRows
private theorem box5188_13_gram23_right_eq : splitChild? row5188Orientation.signs box5188_13_gram23_run24 0 0 2 9 (49564264991083) true = box5188_13_gram23_right := by decide +kernel

private def box5188_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram23_left.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b152532051205397b365b26550626521754053205492519250929132903243214230))).map Grid.toRows)
private def box5188_13_gram24_run0 : Option (Grid 12) := box5188_13_gram24_run0Rows.map Grid.ofRows
private theorem box5188_13_gram24_run0_eq : (box5188_13_gram23_left.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b152532051205397b365b26550626521754053205492519250929132903243214230)) = box5188_13_gram24_run0 := by decide +kernel

private def box5188_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram24_run0.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b152532051205397b365b265506265217540))).map Grid.toRows)
private def box5188_13_gram24_run8 : Option (Grid 12) := box5188_13_gram24_run8Rows.map Grid.ofRows
private theorem box5188_13_gram24_run8_eq : (box5188_13_gram24_run0.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b152532051205397b365b265506265217540)) = box5188_13_gram24_run8 := by decide +kernel

private def box5188_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram24_run8.bind (run row5188Orientation.signs 7 0xb192b291b261b165b194b453b152))).map Grid.toRows)
private def box5188_13_gram24_run16 : Option (Grid 12) := box5188_13_gram24_run16Rows.map Grid.ofRows
private theorem box5188_13_gram24_run16_eq : (box5188_13_gram24_run8.bind (run row5188Orientation.signs 7 0xb192b291b261b165b194b453b152)) = box5188_13_gram24_run16 := by decide +kernel

private theorem box5188_13_gram24_run : box5188_13_gram23_left.bind (run row5188Orientation.signs 23 0xb192b291b261b165b194b453b152532051205397b365b26550626521754053205492519250929132903243214230) = box5188_13_gram24_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0xb192b291b261b165b194b453b152532051205397b365b26550626521754053205492519250929132903243214230 box5188_13_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 7 0xb192b291b261b165b194b453b152532051205397b365b265506265217540 box5188_13_gram24_run8_eq (box5188_13_gram24_run16_eq))

def box5188_13_gram24 : Tree 12 := .close 23 0xb192b291b261b165b194b453b152532051205397b365b26550626521754053205492519250929132903243214230
private theorem box5188_13_gram24_checked : box5188_13_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram24_run (by decide +kernel)

private def box5188_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram23_right.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b152615265329132713251322130539732977295b3657293754372435492652143217540429354925392519291324230))).map Grid.toRows)
private def box5188_13_gram25_run0 : Option (Grid 12) := box5188_13_gram25_run0Rows.map Grid.ofRows
private theorem box5188_13_gram25_run0_eq : (box5188_13_gram23_right.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b152615265329132713251322130539732977295b3657293754372435492652143217540429354925392519291324230)) = box5188_13_gram25_run0 := by decide +kernel

private def box5188_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram25_run0.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b152615265329132713251322130539732977295b36572937543724354926521))).map Grid.toRows)
private def box5188_13_gram25_run8 : Option (Grid 12) := box5188_13_gram25_run8Rows.map Grid.ofRows
private theorem box5188_13_gram25_run8_eq : (box5188_13_gram25_run0.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b152615265329132713251322130539732977295b36572937543724354926521)) = box5188_13_gram25_run8 := by decide +kernel

private def box5188_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram25_run8.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b1526152653291327132513221305397))).map Grid.toRows)
private def box5188_13_gram25_run16 : Option (Grid 12) := box5188_13_gram25_run16Rows.map Grid.ofRows
private theorem box5188_13_gram25_run16_eq : (box5188_13_gram25_run8.bind (run row5188Orientation.signs 8 0xb165b194b45351929172b1526152653291327132513221305397)) = box5188_13_gram25_run16 := by decide +kernel

private def box5188_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram25_run16.bind (run row5188Orientation.signs 5 0xb165b194b45351929172))).map Grid.toRows)
private def box5188_13_gram25_run24 : Option (Grid 12) := box5188_13_gram25_run24Rows.map Grid.ofRows
private theorem box5188_13_gram25_run24_eq : (box5188_13_gram25_run16.bind (run row5188Orientation.signs 5 0xb165b194b45351929172)) = box5188_13_gram25_run24 := by decide +kernel

private theorem box5188_13_gram25_run : box5188_13_gram23_right.bind (run row5188Orientation.signs 29 0xb165b194b45351929172b152615265329132713251322130539732977295b3657293754372435492652143217540429354925392519291324230) = box5188_13_gram25_run24 :=
  run_from_eq row5188Orientation.signs 8 21 0xb165b194b45351929172b152615265329132713251322130539732977295b3657293754372435492652143217540429354925392519291324230 box5188_13_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 13 0xb165b194b45351929172b152615265329132713251322130539732977295b36572937543724354926521 box5188_13_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 5 0xb165b194b45351929172b1526152653291327132513221305397 box5188_13_gram25_run16_eq (box5188_13_gram25_run24_eq)))

def box5188_13_gram25 : Tree 12 := .close 29 0xb165b194b45351929172b152615265329132713251322130539732977295b3657293754372435492652143217540429354925392519291324230
private theorem box5188_13_gram25_checked : box5188_13_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram25_run (by decide +kernel)

def box5188_13_gram23 : Tree 12 := .split 31 0x5362403165214321423021305120321050626132603221303210652143214230213051204210321040314321213042103210429390635192506260322130 2 9 (49564264991083) box5188_13_gram24 box5188_13_gram25
private theorem box5188_13_gram23_checked : box5188_13_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram23_run box5188_13_gram23_left_eq box5188_13_gram23_right_eq box5188_13_gram24_checked box5188_13_gram25_checked

def box5188_13_gram17 : Tree 12 := .split 1 0x5397 2 3 (86627610992118) box5188_13_gram18 box5188_13_gram23
private theorem box5188_13_gram17_checked : box5188_13_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram17_run box5188_13_gram17_left_eq box5188_13_gram17_right_eq box5188_13_gram18_checked box5188_13_gram23_checked

private def box5188_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_13_gram26_run0 : Option (Grid 12) := box5188_13_gram26_run0Rows.map Grid.ofRows
private theorem box5188_13_gram26_run0_eq : (box5188_13_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_13_gram26_run0 := by decide +kernel

private theorem box5188_13_gram26_run : box5188_13_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_13_gram26_run0 :=
  box5188_13_gram26_run0_eq

private def box5188_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram26_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5188_13_gram26_left : Option (Grid 12) := box5188_13_gram26_leftRows.map Grid.ofRows
private theorem box5188_13_gram26_left_eq : splitChild? row5188Orientation.signs box5188_13_gram26_run0 0 0 2 3 (86627610992118) false = box5188_13_gram26_left := by decide +kernel

private def box5188_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram26_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5188_13_gram26_right : Option (Grid 12) := box5188_13_gram26_rightRows.map Grid.ofRows
private theorem box5188_13_gram26_right_eq : splitChild? row5188Orientation.signs box5188_13_gram26_run0 0 0 2 3 (86627610992118) true = box5188_13_gram26_right := by decide +kernel

private def box5188_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram26_left.bind (run row5188Orientation.signs 8 0x50623261652121305120506232616521613051205062603232616521613051205192216390635062963291326032))).map Grid.toRows)
private def box5188_13_gram27_run0 : Option (Grid 12) := box5188_13_gram27_run0Rows.map Grid.ofRows
private theorem box5188_13_gram27_run0_eq : (box5188_13_gram26_left.bind (run row5188Orientation.signs 8 0x50623261652121305120506232616521613051205062603232616521613051205192216390635062963291326032)) = box5188_13_gram27_run0 := by decide +kernel

private def box5188_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram27_run0.bind (run row5188Orientation.signs 8 0x506232616521213051205062326165216130512050626032326165216130))).map Grid.toRows)
private def box5188_13_gram27_run8 : Option (Grid 12) := box5188_13_gram27_run8Rows.map Grid.ofRows
private theorem box5188_13_gram27_run8_eq : (box5188_13_gram27_run0.bind (run row5188Orientation.signs 8 0x506232616521213051205062326165216130512050626032326165216130)) = box5188_13_gram27_run8 := by decide +kernel

private def box5188_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram27_run8.bind (run row5188Orientation.signs 7 0x5062326165212130512050623261))).map Grid.toRows)
private def box5188_13_gram27_run16 : Option (Grid 12) := box5188_13_gram27_run16Rows.map Grid.ofRows
private theorem box5188_13_gram27_run16_eq : (box5188_13_gram27_run8.bind (run row5188Orientation.signs 7 0x5062326165212130512050623261)) = box5188_13_gram27_run16 := by decide +kernel

private theorem box5188_13_gram27_run : box5188_13_gram26_left.bind (run row5188Orientation.signs 23 0x50623261652121305120506232616521613051205062603232616521613051205192216390635062963291326032) = box5188_13_gram27_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x50623261652121305120506232616521613051205062603232616521613051205192216390635062963291326032 box5188_13_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x506232616521213051205062326165216130512050626032326165216130 box5188_13_gram27_run8_eq (box5188_13_gram27_run16_eq))

private def box5188_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram27_run16 0 0 2 9 (49564264991083) false).map Grid.toRows)
private def box5188_13_gram27_left : Option (Grid 12) := box5188_13_gram27_leftRows.map Grid.ofRows
private theorem box5188_13_gram27_left_eq : splitChild? row5188Orientation.signs box5188_13_gram27_run16 0 0 2 9 (49564264991083) false = box5188_13_gram27_left := by decide +kernel

private def box5188_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram27_run16 0 0 2 9 (49564264991083) true).map Grid.toRows)
private def box5188_13_gram27_right : Option (Grid 12) := box5188_13_gram27_rightRows.map Grid.ofRows
private theorem box5188_13_gram27_right_eq : splitChild? row5188Orientation.signs box5188_13_gram27_run16 0 0 2 9 (49564264991083) true = box5188_13_gram27_right := by decide +kernel

private def box5188_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram27_left.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b26553925192509253629652905296329132903265215120))).map Grid.toRows)
private def box5188_13_gram28_run0 : Option (Grid 12) := box5188_13_gram28_run0Rows.map Grid.ofRows
private theorem box5188_13_gram28_run0_eq : (box5188_13_gram27_left.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b26553925192509253629652905296329132903265215120)) = box5188_13_gram28_run0 := by decide +kernel

private def box5188_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run0.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b265539251925092))).map Grid.toRows)
private def box5188_13_gram28_run8 : Option (Grid 12) := box5188_13_gram28_run8Rows.map Grid.ofRows
private theorem box5188_13_gram28_run8_eq : (box5188_13_gram28_run0.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b265539251925092)) = box5188_13_gram28_run8 := by decide +kernel

private def box5188_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run8.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b1524091))).map Grid.toRows)
private def box5188_13_gram28_run16 : Option (Grid 12) := box5188_13_gram28_run16Rows.map Grid.ofRows
private theorem box5188_13_gram28_run16_eq : (box5188_13_gram28_run8.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b1524091)) = box5188_13_gram28_run16 := by decide +kernel

private def box5188_13_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run16.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165))).map Grid.toRows)
private def box5188_13_gram28_run24 : Option (Grid 12) := box5188_13_gram28_run24Rows.map Grid.ofRows
private theorem box5188_13_gram28_run24_eq : (box5188_13_gram28_run16.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165)) = box5188_13_gram28_run24 := by decide +kernel

private def box5188_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run24.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b0625062))).map Grid.toRows)
private def box5188_13_gram28_run32 : Option (Grid 12) := box5188_13_gram28_run32Rows.map Grid.ofRows
private theorem box5188_13_gram28_run32_eq : (box5188_13_gram28_run24.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b0625062)) = box5188_13_gram28_run32 := by decide +kernel

private def box5188_13_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run32.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165))).map Grid.toRows)
private def box5188_13_gram28_run40 : Option (Grid 12) := box5188_13_gram28_run40Rows.map Grid.ofRows
private theorem box5188_13_gram28_run40_eq : (box5188_13_gram28_run32.bind (run row5188Orientation.signs 8 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165)) = box5188_13_gram28_run40 := by decide +kernel

private def box5188_13_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram28_run40.bind (run row5188Orientation.signs 6 0xb651652151b621b661b5b165))).map Grid.toRows)
private def box5188_13_gram28_run48 : Option (Grid 12) := box5188_13_gram28_run48Rows.map Grid.ofRows
private theorem box5188_13_gram28_run48_eq : (box5188_13_gram28_run40.bind (run row5188Orientation.signs 6 0xb651652151b621b661b5b165)) = box5188_13_gram28_run48 := by decide +kernel

private theorem box5188_13_gram28_run : box5188_13_gram27_left.bind (run row5188Orientation.signs 54 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b26553925192509253629652905296329132903265215120) = box5188_13_gram28_run48 :=
  run_from_eq row5188Orientation.signs 8 46 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b26553925192509253629652905296329132903265215120 box5188_13_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 38 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b265539251925092 box5188_13_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 30 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b1524091 box5188_13_gram28_run16_eq (run_from_eq row5188Orientation.signs 8 22 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165 box5188_13_gram28_run24_eq (run_from_eq row5188Orientation.signs 8 14 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b0625062 box5188_13_gram28_run32_eq (run_from_eq row5188Orientation.signs 8 6 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165 box5188_13_gram28_run40_eq (box5188_13_gram28_run48_eq))))))

def box5188_13_gram28 : Tree 12 := .close 54 0xb651652151b621b661b5b165b194b293b45165215490b470b396b165b065b194b793516396535362b06250629052b251b0516521b487b396b365b165b065b194b793516353625062b152409165219620b396b365b26553925192509253629652905296329132903265215120
private theorem box5188_13_gram28_checked : box5188_13_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram28_run (by decide +kernel)

private def box5188_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram27_right.bind (run row5188Orientation.signs 8 0x54935492536240314321b265b1944293432151204293432142904295905291329032))).map Grid.toRows)
private def box5188_13_gram29_run0 : Option (Grid 12) := box5188_13_gram29_run0Rows.map Grid.ofRows
private theorem box5188_13_gram29_run0_eq : (box5188_13_gram27_right.bind (run row5188Orientation.signs 8 0x54935492536240314321b265b1944293432151204293432142904295905291329032)) = box5188_13_gram29_run0 := by decide +kernel

private def box5188_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram29_run0.bind (run row5188Orientation.signs 8 0x54935492536240314321b265b19442934321))).map Grid.toRows)
private def box5188_13_gram29_run8 : Option (Grid 12) := box5188_13_gram29_run8Rows.map Grid.ofRows
private theorem box5188_13_gram29_run8_eq : (box5188_13_gram29_run0.bind (run row5188Orientation.signs 8 0x54935492536240314321b265b19442934321)) = box5188_13_gram29_run8 := by decide +kernel

private def box5188_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram29_run8.bind (run row5188Orientation.signs 1 0x5493))).map Grid.toRows)
private def box5188_13_gram29_run16 : Option (Grid 12) := box5188_13_gram29_run16Rows.map Grid.ofRows
private theorem box5188_13_gram29_run16_eq : (box5188_13_gram29_run8.bind (run row5188Orientation.signs 1 0x5493)) = box5188_13_gram29_run16 := by decide +kernel

private theorem box5188_13_gram29_run : box5188_13_gram27_right.bind (run row5188Orientation.signs 17 0x54935492536240314321b265b1944293432151204293432142904295905291329032) = box5188_13_gram29_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x54935492536240314321b265b1944293432151204293432142904295905291329032 box5188_13_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x54935492536240314321b265b19442934321 box5188_13_gram29_run8_eq (box5188_13_gram29_run16_eq))

private def box5188_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram29_run16 0 0 3 9 (-48335359053795) false).map Grid.toRows)
private def box5188_13_gram29_left : Option (Grid 12) := box5188_13_gram29_leftRows.map Grid.ofRows
private theorem box5188_13_gram29_left_eq : splitChild? row5188Orientation.signs box5188_13_gram29_run16 0 0 3 9 (-48335359053795) false = box5188_13_gram29_left := by decide +kernel

private def box5188_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram29_run16 0 0 3 9 (-48335359053795) true).map Grid.toRows)
private def box5188_13_gram29_right : Option (Grid 12) := box5188_13_gram29_rightRows.map Grid.ofRows
private theorem box5188_13_gram29_right_eq : splitChild? row5188Orientation.signs box5188_13_gram29_run16 0 0 3 9 (-48335359053795) true = box5188_13_gram29_right := by decide +kernel

private def box5188_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram29_left.bind (run row5188Orientation.signs 8 0xb651b541652151b6b165b1545493b152513265215397b495b1945392519291327540))).map Grid.toRows)
private def box5188_13_gram30_run0 : Option (Grid 12) := box5188_13_gram30_run0Rows.map Grid.ofRows
private theorem box5188_13_gram30_run0_eq : (box5188_13_gram29_left.bind (run row5188Orientation.signs 8 0xb651b541652151b6b165b1545493b152513265215397b495b1945392519291327540)) = box5188_13_gram30_run0 := by decide +kernel

private def box5188_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram30_run0.bind (run row5188Orientation.signs 8 0xb651b541652151b6b165b1545493b1525132))).map Grid.toRows)
private def box5188_13_gram30_run8 : Option (Grid 12) := box5188_13_gram30_run8Rows.map Grid.ofRows
private theorem box5188_13_gram30_run8_eq : (box5188_13_gram30_run0.bind (run row5188Orientation.signs 8 0xb651b541652151b6b165b1545493b1525132)) = box5188_13_gram30_run8 := by decide +kernel

private def box5188_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram30_run8.bind (run row5188Orientation.signs 1 0xb651))).map Grid.toRows)
private def box5188_13_gram30_run16 : Option (Grid 12) := box5188_13_gram30_run16Rows.map Grid.ofRows
private theorem box5188_13_gram30_run16_eq : (box5188_13_gram30_run8.bind (run row5188Orientation.signs 1 0xb651)) = box5188_13_gram30_run16 := by decide +kernel

private theorem box5188_13_gram30_run : box5188_13_gram29_left.bind (run row5188Orientation.signs 17 0xb651b541652151b6b165b1545493b152513265215397b495b1945392519291327540) = box5188_13_gram30_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0xb651b541652151b6b165b1545493b152513265215397b495b1945392519291327540 box5188_13_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 1 0xb651b541652151b6b165b1545493b1525132 box5188_13_gram30_run8_eq (box5188_13_gram30_run16_eq))

def box5188_13_gram30 : Tree 12 := .close 17 0xb651b541652151b6b165b1545493b152513265215397b495b1945392519291327540
private theorem box5188_13_gram30_checked : box5188_13_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram30_run (by decide +kernel)

private def box5188_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram29_right.bind (run row5188Orientation.signs 8 0x605265b151b6b165b1545493516353626521b495b1955194549350929132))).map Grid.toRows)
private def box5188_13_gram31_run0 : Option (Grid 12) := box5188_13_gram31_run0Rows.map Grid.ofRows
private theorem box5188_13_gram31_run0_eq : (box5188_13_gram29_right.bind (run row5188Orientation.signs 8 0x605265b151b6b165b1545493516353626521b495b1955194549350929132)) = box5188_13_gram31_run0 := by decide +kernel

private def box5188_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram31_run0.bind (run row5188Orientation.signs 7 0x605265b151b6b165b15454935163))).map Grid.toRows)
private def box5188_13_gram31_run8 : Option (Grid 12) := box5188_13_gram31_run8Rows.map Grid.ofRows
private theorem box5188_13_gram31_run8_eq : (box5188_13_gram31_run0.bind (run row5188Orientation.signs 7 0x605265b151b6b165b15454935163)) = box5188_13_gram31_run8 := by decide +kernel

private theorem box5188_13_gram31_run : box5188_13_gram29_right.bind (run row5188Orientation.signs 15 0x605265b151b6b165b1545493516353626521b495b1955194549350929132) = box5188_13_gram31_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x605265b151b6b165b1545493516353626521b495b1955194549350929132 box5188_13_gram31_run0_eq (box5188_13_gram31_run8_eq)

def box5188_13_gram31 : Tree 12 := .close 15 0x605265b151b6b165b1545493516353626521b495b1955194549350929132
private theorem box5188_13_gram31_checked : box5188_13_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram31_run (by decide +kernel)

def box5188_13_gram29 : Tree 12 := .split 17 0x54935492536240314321b265b1944293432151204293432142904295905291329032 3 9 (-48335359053795) box5188_13_gram30 box5188_13_gram31
private theorem box5188_13_gram29_checked : box5188_13_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram29_run box5188_13_gram29_left_eq box5188_13_gram29_right_eq box5188_13_gram30_checked box5188_13_gram31_checked

def box5188_13_gram27 : Tree 12 := .split 23 0x50623261652121305120506232616521613051205062603232616521613051205192216390635062963291326032 2 9 (49564264991083) box5188_13_gram28 box5188_13_gram29
private theorem box5188_13_gram27_checked : box5188_13_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram27_run box5188_13_gram27_left_eq box5188_13_gram27_right_eq box5188_13_gram28_checked box5188_13_gram29_checked

private def box5188_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram26_right.bind (run row5188Orientation.signs 8 0x403165214321425142905320512051925092506290529132613290326032403143212130421032105062603265212130512032109063519250629632913260322130321042932130))).map Grid.toRows)
private def box5188_13_gram32_run0 : Option (Grid 12) := box5188_13_gram32_run0Rows.map Grid.ofRows
private theorem box5188_13_gram32_run0_eq : (box5188_13_gram26_right.bind (run row5188Orientation.signs 8 0x403165214321425142905320512051925092506290529132613290326032403143212130421032105062603265212130512032109063519250629632913260322130321042932130)) = box5188_13_gram32_run0 := by decide +kernel

private def box5188_13_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_run0.bind (run row5188Orientation.signs 8 0x4031652143214251429053205120519250925062905291326132903260324031432121304210321050626032652121305120321090635192))).map Grid.toRows)
private def box5188_13_gram32_run8 : Option (Grid 12) := box5188_13_gram32_run8Rows.map Grid.ofRows
private theorem box5188_13_gram32_run8_eq : (box5188_13_gram32_run0.bind (run row5188Orientation.signs 8 0x4031652143214251429053205120519250925062905291326132903260324031432121304210321050626032652121305120321090635192)) = box5188_13_gram32_run8 := by decide +kernel

private def box5188_13_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_run8.bind (run row5188Orientation.signs 8 0x40316521432142514290532051205192509250629052913261329032603240314321213042103210))).map Grid.toRows)
private def box5188_13_gram32_run16 : Option (Grid 12) := box5188_13_gram32_run16Rows.map Grid.ofRows
private theorem box5188_13_gram32_run16_eq : (box5188_13_gram32_run8.bind (run row5188Orientation.signs 8 0x40316521432142514290532051205192509250629052913261329032603240314321213042103210)) = box5188_13_gram32_run16 := by decide +kernel

private def box5188_13_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_run16.bind (run row5188Orientation.signs 8 0x403165214321425142905320512051925092506290529132))).map Grid.toRows)
private def box5188_13_gram32_run24 : Option (Grid 12) := box5188_13_gram32_run24Rows.map Grid.ofRows
private theorem box5188_13_gram32_run24_eq : (box5188_13_gram32_run16.bind (run row5188Orientation.signs 8 0x403165214321425142905320512051925092506290529132)) = box5188_13_gram32_run24 := by decide +kernel

private def box5188_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_run24.bind (run row5188Orientation.signs 4 0x4031652143214251))).map Grid.toRows)
private def box5188_13_gram32_run32 : Option (Grid 12) := box5188_13_gram32_run32Rows.map Grid.ofRows
private theorem box5188_13_gram32_run32_eq : (box5188_13_gram32_run24.bind (run row5188Orientation.signs 4 0x4031652143214251)) = box5188_13_gram32_run32 := by decide +kernel

private theorem box5188_13_gram32_run : box5188_13_gram26_right.bind (run row5188Orientation.signs 36 0x403165214321425142905320512051925092506290529132613290326032403143212130421032105062603265212130512032109063519250629632913260322130321042932130) = box5188_13_gram32_run32 :=
  run_from_eq row5188Orientation.signs 8 28 0x403165214321425142905320512051925092506290529132613290326032403143212130421032105062603265212130512032109063519250629632913260322130321042932130 box5188_13_gram32_run0_eq (run_from_eq row5188Orientation.signs 8 20 0x4031652143214251429053205120519250925062905291326132903260324031432121304210321050626032652121305120321090635192 box5188_13_gram32_run8_eq (run_from_eq row5188Orientation.signs 8 12 0x40316521432142514290532051205192509250629052913261329032603240314321213042103210 box5188_13_gram32_run16_eq (run_from_eq row5188Orientation.signs 8 4 0x403165214321425142905320512051925092506290529132 box5188_13_gram32_run24_eq (box5188_13_gram32_run32_eq))))

private def box5188_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram32_run32 0 0 2 9 (49564264991083) false).map Grid.toRows)
private def box5188_13_gram32_left : Option (Grid 12) := box5188_13_gram32_leftRows.map Grid.ofRows
private theorem box5188_13_gram32_left_eq : splitChild? row5188Orientation.signs box5188_13_gram32_run32 0 0 2 9 (49564264991083) false = box5188_13_gram32_left := by decide +kernel

private def box5188_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram32_run32 0 0 2 9 (49564264991083) true).map Grid.toRows)
private def box5188_13_gram32_right : Option (Grid 12) := box5188_13_gram32_rightRows.map Grid.ofRows
private theorem box5188_13_gram32_right_eq : splitChild? row5188Orientation.signs box5188_13_gram32_run32 0 0 2 9 (49564264991083) true = box5188_13_gram32_right := by decide +kernel

private def box5188_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_left.bind (run row5188Orientation.signs 8 0xb165b1945163b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230))).map Grid.toRows)
private def box5188_13_gram33_run0 : Option (Grid 12) := box5188_13_gram33_run0Rows.map Grid.ofRows
private theorem box5188_13_gram33_run0_eq : (box5188_13_gram32_left.bind (run row5188Orientation.signs 8 0xb165b1945163b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230)) = box5188_13_gram33_run0 := by decide +kernel

private def box5188_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram33_run0.bind (run row5188Orientation.signs 8 0xb165b1945163b453539261529132652143215490429093205320b195b36542535392))).map Grid.toRows)
private def box5188_13_gram33_run8 : Option (Grid 12) := box5188_13_gram33_run8Rows.map Grid.ofRows
private theorem box5188_13_gram33_run8_eq : (box5188_13_gram33_run0.bind (run row5188Orientation.signs 8 0xb165b1945163b453539261529132652143215490429093205320b195b36542535392)) = box5188_13_gram33_run8 := by decide +kernel

private def box5188_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram33_run8.bind (run row5188Orientation.signs 8 0xb165b1945163b45353926152913265214321))).map Grid.toRows)
private def box5188_13_gram33_run16 : Option (Grid 12) := box5188_13_gram33_run16Rows.map Grid.ofRows
private theorem box5188_13_gram33_run16_eq : (box5188_13_gram33_run8.bind (run row5188Orientation.signs 8 0xb165b1945163b45353926152913265214321)) = box5188_13_gram33_run16 := by decide +kernel

private def box5188_13_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram33_run16.bind (run row5188Orientation.signs 1 0xb165))).map Grid.toRows)
private def box5188_13_gram33_run24 : Option (Grid 12) := box5188_13_gram33_run24Rows.map Grid.ofRows
private theorem box5188_13_gram33_run24_eq : (box5188_13_gram33_run16.bind (run row5188Orientation.signs 1 0xb165)) = box5188_13_gram33_run24 := by decide +kernel

private theorem box5188_13_gram33_run : box5188_13_gram32_left.bind (run row5188Orientation.signs 25 0xb165b1945163b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230) = box5188_13_gram33_run24 :=
  run_from_eq row5188Orientation.signs 8 17 0xb165b1945163b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230 box5188_13_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 9 0xb165b1945163b453539261529132652143215490429093205320b195b36542535392 box5188_13_gram33_run8_eq (run_from_eq row5188Orientation.signs 8 1 0xb165b1945163b45353926152913265214321 box5188_13_gram33_run16_eq (box5188_13_gram33_run24_eq)))

def box5188_13_gram33 : Tree 12 := .close 25 0xb165b1945163b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230
private theorem box5188_13_gram33_checked : box5188_13_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram33_run (by decide +kernel)

private def box5188_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram32_right.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230b3964295539251929632913243214230))).map Grid.toRows)
private def box5188_13_gram34_run0 : Option (Grid 12) := box5188_13_gram34_run0Rows.map Grid.ofRows
private theorem box5188_13_gram34_run0_eq : (box5188_13_gram32_right.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230b3964295539251929632913243214230)) = box5188_13_gram34_run0 := by decide +kernel

private def box5188_13_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram34_run0.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230))).map Grid.toRows)
private def box5188_13_gram34_run8 : Option (Grid 12) := box5188_13_gram34_run8Rows.map Grid.ofRows
private theorem box5188_13_gram34_run8_eq : (box5188_13_gram34_run0.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230)) = box5188_13_gram34_run8 := by decide +kernel

private def box5188_13_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram34_run8.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b152652143214230))).map Grid.toRows)
private def box5188_13_gram34_run16 : Option (Grid 12) := box5188_13_gram34_run16Rows.map Grid.ofRows
private theorem box5188_13_gram34_run16_eq : (box5188_13_gram34_run8.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b152652143214230)) = box5188_13_gram34_run16 := by decide +kernel

private def box5188_13_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram34_run16.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465))).map Grid.toRows)
private def box5188_13_gram34_run24 : Option (Grid 12) := box5188_13_gram34_run24Rows.map Grid.ofRows
private theorem box5188_13_gram34_run24_eq : (box5188_13_gram34_run16.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465)) = box5188_13_gram34_run24 := by decide +kernel

private def box5188_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram34_run24.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165))).map Grid.toRows)
private def box5188_13_gram34_run32 : Option (Grid 12) := box5188_13_gram34_run32Rows.map Grid.ofRows
private theorem box5188_13_gram34_run32_eq : (box5188_13_gram34_run24.bind (run row5188Orientation.signs 8 0x41626452615265b14251423051b664b561b5b465b165)) = box5188_13_gram34_run32 := by decide +kernel

private def box5188_13_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram34_run32.bind (run row5188Orientation.signs 3 0x416264526152))).map Grid.toRows)
private def box5188_13_gram34_run40 : Option (Grid 12) := box5188_13_gram34_run40Rows.map Grid.ofRows
private theorem box5188_13_gram34_run40_eq : (box5188_13_gram34_run32.bind (run row5188Orientation.signs 3 0x416264526152)) = box5188_13_gram34_run40 := by decide +kernel

private theorem box5188_13_gram34_run : box5188_13_gram32_right.bind (run row5188Orientation.signs 43 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230b3964295539251929632913243214230) = box5188_13_gram34_run40 :=
  run_from_eq row5188Orientation.signs 8 35 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230b3964295539251929632913243214230 box5188_13_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 27 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230 box5188_13_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 19 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b152652143214230 box5188_13_gram34_run16_eq (run_from_eq row5188Orientation.signs 8 11 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465 box5188_13_gram34_run24_eq (run_from_eq row5188Orientation.signs 8 3 0x41626452615265b14251423051b664b561b5b465b165 box5188_13_gram34_run32_eq (box5188_13_gram34_run40_eq)))))

def box5188_13_gram34 : Tree 12 := .close 43 0x41626452615265b14251423051b664b561b5b465b165b194b132b26140316421b32164b9b465b1945493b4536452b15265214321423064b9b495b26554935492403143214230b3964295539251929632913243214230
private theorem box5188_13_gram34_checked : box5188_13_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram34_run (by decide +kernel)

def box5188_13_gram32 : Tree 12 := .split 36 0x403165214321425142905320512051925092506290529132613290326032403143212130421032105062603265212130512032109063519250629632913260322130321042932130 2 9 (49564264991083) box5188_13_gram33 box5188_13_gram34
private theorem box5188_13_gram32_checked : box5188_13_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram32_run box5188_13_gram32_left_eq box5188_13_gram32_right_eq box5188_13_gram33_checked box5188_13_gram34_checked

def box5188_13_gram26 : Tree 12 := .split 1 0x5397 2 3 (86627610992118) box5188_13_gram27 box5188_13_gram32
private theorem box5188_13_gram26_checked : box5188_13_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram26_run box5188_13_gram26_left_eq box5188_13_gram26_right_eq box5188_13_gram27_checked box5188_13_gram32_checked

def box5188_13_gram16 : Tree 12 := .split 0 0x0 3 9 (-68988426005261) box5188_13_gram17 box5188_13_gram26
theorem box5188_13_gram16_checked : box5188_13_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram16_run box5188_13_gram16_left_eq box5188_13_gram16_right_eq box5188_13_gram17_checked box5188_13_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

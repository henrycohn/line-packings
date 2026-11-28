module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.Bounds

/-! # Gram checks for row 5188 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_10_gram15_run : box5188_10_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_10_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_10_gram1_right

private def box5188_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram1_right 0 0 2 9 (69685450903131) false).map Grid.toRows)
private def box5188_10_gram15_left : Option (Grid 12) := box5188_10_gram15_leftRows.map Grid.ofRows
private theorem box5188_10_gram15_left_eq : splitChild? row5188Orientation.signs box5188_10_gram1_right 0 0 2 9 (69685450903131) false = box5188_10_gram15_left := by decide +kernel

private def box5188_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram1_right 0 0 2 9 (69685450903131) true).map Grid.toRows)
private def box5188_10_gram15_right : Option (Grid 12) := box5188_10_gram15_rightRows.map Grid.ofRows
private theorem box5188_10_gram15_right_eq : splitChild? row5188Orientation.signs box5188_10_gram1_right 0 0 2 9 (69685450903131) true = box5188_10_gram15_right := by decide +kernel

private theorem box5188_10_gram16_run : box5188_10_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_10_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_10_gram15_left

private def box5188_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram15_left 0 0 3 9 (-67316778871386) false).map Grid.toRows)
private def box5188_10_gram16_left : Option (Grid 12) := box5188_10_gram16_leftRows.map Grid.ofRows
private theorem box5188_10_gram16_left_eq : splitChild? row5188Orientation.signs box5188_10_gram15_left 0 0 3 9 (-67316778871386) false = box5188_10_gram16_left := by decide +kernel

private def box5188_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram15_left 0 0 3 9 (-67316778871386) true).map Grid.toRows)
private def box5188_10_gram16_right : Option (Grid 12) := box5188_10_gram16_rightRows.map Grid.ofRows
private theorem box5188_10_gram16_right_eq : splitChild? row5188Orientation.signs box5188_10_gram15_left 0 0 3 9 (-67316778871386) true = box5188_10_gram16_right := by decide +kernel

private def box5188_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_10_gram17_run0 : Option (Grid 12) := box5188_10_gram17_run0Rows.map Grid.ofRows
private theorem box5188_10_gram17_run0_eq : (box5188_10_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_10_gram17_run0 := by decide +kernel

private theorem box5188_10_gram17_run : box5188_10_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_10_gram17_run0 :=
  box5188_10_gram17_run0_eq

private def box5188_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram17_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram17_left : Option (Grid 12) := box5188_10_gram17_leftRows.map Grid.ofRows
private theorem box5188_10_gram17_left_eq : splitChild? row5188Orientation.signs box5188_10_gram17_run0 0 0 2 3 (84284520455914) false = box5188_10_gram17_left := by decide +kernel

private def box5188_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram17_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram17_right : Option (Grid 12) := box5188_10_gram17_rightRows.map Grid.ofRows
private theorem box5188_10_gram17_right_eq : splitChild? row5188Orientation.signs box5188_10_gram17_run0 0 0 2 3 (84284520455914) true = box5188_10_gram17_right := by decide +kernel

private def box5188_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram17_left.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130213051205192506260323261652161302130512060323261613021635192506291326032326172302130))).map Grid.toRows)
private def box5188_10_gram18_run0 : Option (Grid 12) := box5188_10_gram18_run0Rows.map Grid.ofRows
private theorem box5188_10_gram18_run0_eq : (box5188_10_gram17_left.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130213051205192506260323261652161302130512060323261613021635192506291326032326172302130)) = box5188_10_gram18_run0 := by decide +kernel

private def box5188_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205362506260323261652161302130512051925062603232616521613021305120603232616130))).map Grid.toRows)
private def box5188_10_gram18_run8 : Option (Grid 12) := box5188_10_gram18_run8Rows.map Grid.ofRows
private theorem box5188_10_gram18_run8_eq : (box5188_10_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205362506260323261652161302130512051925062603232616521613021305120603232616130)) = box5188_10_gram18_run8 := by decide +kernel

private def box5188_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram18_run8.bind (run row5188Orientation.signs 8 0x2130512053625062603232616521613021305120519250626032))).map Grid.toRows)
private def box5188_10_gram18_run16 : Option (Grid 12) := box5188_10_gram18_run16Rows.map Grid.ofRows
private theorem box5188_10_gram18_run16_eq : (box5188_10_gram18_run8.bind (run row5188Orientation.signs 8 0x2130512053625062603232616521613021305120519250626032)) = box5188_10_gram18_run16 := by decide +kernel

private def box5188_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram18_run16.bind (run row5188Orientation.signs 5 0x21305120536250626032))).map Grid.toRows)
private def box5188_10_gram18_run24 : Option (Grid 12) := box5188_10_gram18_run24Rows.map Grid.ofRows
private theorem box5188_10_gram18_run24_eq : (box5188_10_gram18_run16.bind (run row5188Orientation.signs 5 0x21305120536250626032)) = box5188_10_gram18_run24 := by decide +kernel

private theorem box5188_10_gram18_run : box5188_10_gram17_left.bind (run row5188Orientation.signs 29 0x21305120536250626032326165216130213051205192506260323261652161302130512060323261613021635192506291326032326172302130) = box5188_10_gram18_run24 :=
  run_from_eq row5188Orientation.signs 8 21 0x21305120536250626032326165216130213051205192506260323261652161302130512060323261613021635192506291326032326172302130 box5188_10_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 13 0x213051205362506260323261652161302130512051925062603232616521613021305120603232616130 box5188_10_gram18_run8_eq (run_from_eq row5188Orientation.signs 8 5 0x2130512053625062603232616521613021305120519250626032 box5188_10_gram18_run16_eq (box5188_10_gram18_run24_eq)))

private def box5188_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram18_run24 0 0 2 9 (47045584883690) false).map Grid.toRows)
private def box5188_10_gram18_left : Option (Grid 12) := box5188_10_gram18_leftRows.map Grid.ofRows
private theorem box5188_10_gram18_left_eq : splitChild? row5188Orientation.signs box5188_10_gram18_run24 0 0 2 9 (47045584883690) false = box5188_10_gram18_left := by decide +kernel

private def box5188_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram18_run24 0 0 2 9 (47045584883690) true).map Grid.toRows)
private def box5188_10_gram18_right : Option (Grid 12) := box5188_10_gram18_rightRows.map Grid.ofRows
private theorem box5188_10_gram18_right_eq : splitChild? row5188Orientation.signs box5188_10_gram18_run24 0 0 2 9 (47045584883690) true = box5188_10_gram18_right := by decide +kernel

private def box5188_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram18_left.bind (run row5188Orientation.signs 8 0x51305120539721635063536250626152513275216521512053975062752165217295729351929132))).map Grid.toRows)
private def box5188_10_gram19_run0 : Option (Grid 12) := box5188_10_gram19_run0Rows.map Grid.ofRows
private theorem box5188_10_gram19_run0_eq : (box5188_10_gram18_left.bind (run row5188Orientation.signs 8 0x51305120539721635063536250626152513275216521512053975062752165217295729351929132)) = box5188_10_gram19_run0 := by decide +kernel

private def box5188_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram19_run0.bind (run row5188Orientation.signs 8 0x513051205397216350635362506261525132752165215120))).map Grid.toRows)
private def box5188_10_gram19_run8 : Option (Grid 12) := box5188_10_gram19_run8Rows.map Grid.ofRows
private theorem box5188_10_gram19_run8_eq : (box5188_10_gram19_run0.bind (run row5188Orientation.signs 8 0x513051205397216350635362506261525132752165215120)) = box5188_10_gram19_run8 := by decide +kernel

private def box5188_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram19_run8.bind (run row5188Orientation.signs 4 0x5130512053972163))).map Grid.toRows)
private def box5188_10_gram19_run16 : Option (Grid 12) := box5188_10_gram19_run16Rows.map Grid.ofRows
private theorem box5188_10_gram19_run16_eq : (box5188_10_gram19_run8.bind (run row5188Orientation.signs 4 0x5130512053972163)) = box5188_10_gram19_run16 := by decide +kernel

private theorem box5188_10_gram19_run : box5188_10_gram18_left.bind (run row5188Orientation.signs 20 0x51305120539721635063536250626152513275216521512053975062752165217295729351929132) = box5188_10_gram19_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x51305120539721635063536250626152513275216521512053975062752165217295729351929132 box5188_10_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x513051205397216350635362506261525132752165215120 box5188_10_gram19_run8_eq (box5188_10_gram19_run16_eq))

def box5188_10_gram19 : Tree 12 := .close 20 0x51305120539721635063536250626152513275216521512053975062752165217295729351929132
private theorem box5188_10_gram19_checked : box5188_10_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram19_run (by decide +kernel)

private def box5188_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram18_right.bind (run row5188Orientation.signs 8 0x503250212130539732977295756372635392506293527621539732977295752165217693519271325132962172955163539251929132))).map Grid.toRows)
private def box5188_10_gram20_run0 : Option (Grid 12) := box5188_10_gram20_run0Rows.map Grid.ofRows
private theorem box5188_10_gram20_run0_eq : (box5188_10_gram18_right.bind (run row5188Orientation.signs 8 0x503250212130539732977295756372635392506293527621539732977295752165217693519271325132962172955163539251929132)) = box5188_10_gram20_run0 := by decide +kernel

private def box5188_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram20_run0.bind (run row5188Orientation.signs 8 0x5032502121305397329772957563726353925062935276215397329772957521652176935192))).map Grid.toRows)
private def box5188_10_gram20_run8 : Option (Grid 12) := box5188_10_gram20_run8Rows.map Grid.ofRows
private theorem box5188_10_gram20_run8_eq : (box5188_10_gram20_run0.bind (run row5188Orientation.signs 8 0x5032502121305397329772957563726353925062935276215397329772957521652176935192)) = box5188_10_gram20_run8 := by decide +kernel

private def box5188_10_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram20_run8.bind (run row5188Orientation.signs 8 0x50325021213053973297729575637263539250629352))).map Grid.toRows)
private def box5188_10_gram20_run16 : Option (Grid 12) := box5188_10_gram20_run16Rows.map Grid.ofRows
private theorem box5188_10_gram20_run16_eq : (box5188_10_gram20_run8.bind (run row5188Orientation.signs 8 0x50325021213053973297729575637263539250629352)) = box5188_10_gram20_run16 := by decide +kernel

private def box5188_10_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram20_run16.bind (run row5188Orientation.signs 3 0x503250212130))).map Grid.toRows)
private def box5188_10_gram20_run24 : Option (Grid 12) := box5188_10_gram20_run24Rows.map Grid.ofRows
private theorem box5188_10_gram20_run24_eq : (box5188_10_gram20_run16.bind (run row5188Orientation.signs 3 0x503250212130)) = box5188_10_gram20_run24 := by decide +kernel

private theorem box5188_10_gram20_run : box5188_10_gram18_right.bind (run row5188Orientation.signs 27 0x503250212130539732977295756372635392506293527621539732977295752165217693519271325132962172955163539251929132) = box5188_10_gram20_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x503250212130539732977295756372635392506293527621539732977295752165217693519271325132962172955163539251929132 box5188_10_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x5032502121305397329772957563726353925062935276215397329772957521652176935192 box5188_10_gram20_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x50325021213053973297729575637263539250629352 box5188_10_gram20_run16_eq (box5188_10_gram20_run24_eq)))

def box5188_10_gram20 : Tree 12 := .close 27 0x503250212130539732977295756372635392506293527621539732977295752165217693519271325132962172955163539251929132
private theorem box5188_10_gram20_checked : box5188_10_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram20_run (by decide +kernel)

def box5188_10_gram18 : Tree 12 := .split 29 0x21305120536250626032326165216130213051205192506260323261652161302130512060323261613021635192506291326032326172302130 2 9 (47045584883690) box5188_10_gram19 box5188_10_gram20
private theorem box5188_10_gram18_checked : box5188_10_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram18_run box5188_10_gram18_left_eq box5188_10_gram18_right_eq box5188_10_gram19_checked box5188_10_gram20_checked

private def box5188_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram17_right.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b26543214230213042103210403165214321213051204210321042935192506260322130))).map Grid.toRows)
private def box5188_10_gram21_run0 : Option (Grid 12) := box5188_10_gram21_run0Rows.map Grid.ofRows
private theorem box5188_10_gram21_run0_eq : (box5188_10_gram17_right.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b26543214230213042103210403165214321213051204210321042935192506260322130)) = box5188_10_gram21_run0 := by decide +kernel

private def box5188_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_run0.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b265432142302130421032104031652143212130))).map Grid.toRows)
private def box5188_10_gram21_run8 : Option (Grid 12) := box5188_10_gram21_run8Rows.map Grid.ofRows
private theorem box5188_10_gram21_run8_eq : (box5188_10_gram21_run0.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b265432142302130421032104031652143212130)) = box5188_10_gram21_run8 := by decide +kernel

private def box5188_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_run8.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b2654321))).map Grid.toRows)
private def box5188_10_gram21_run16 : Option (Grid 12) := box5188_10_gram21_run16Rows.map Grid.ofRows
private theorem box5188_10_gram21_run16_eq : (box5188_10_gram21_run8.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b2654321)) = box5188_10_gram21_run16 := by decide +kernel

private def box5188_10_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_run16.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130))).map Grid.toRows)
private def box5188_10_gram21_run24 : Option (Grid 12) := box5188_10_gram21_run24Rows.map Grid.ofRows
private theorem box5188_10_gram21_run24_eq : (box5188_10_gram21_run16.bind (run row5188Orientation.signs 8 0x5492506240316521432142305120321090635192536250629132613260324031432142302130)) = box5188_10_gram21_run24 := by decide +kernel

private def box5188_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_run24.bind (run row5188Orientation.signs 8 0x54925062403165214321423051203210906351925362))).map Grid.toRows)
private def box5188_10_gram21_run32 : Option (Grid 12) := box5188_10_gram21_run32Rows.map Grid.ofRows
private theorem box5188_10_gram21_run32_eq : (box5188_10_gram21_run24.bind (run row5188Orientation.signs 8 0x54925062403165214321423051203210906351925362)) = box5188_10_gram21_run32 := by decide +kernel

private def box5188_10_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_run32.bind (run row5188Orientation.signs 3 0x549250624031))).map Grid.toRows)
private def box5188_10_gram21_run40 : Option (Grid 12) := box5188_10_gram21_run40Rows.map Grid.ofRows
private theorem box5188_10_gram21_run40_eq : (box5188_10_gram21_run32.bind (run row5188Orientation.signs 3 0x549250624031)) = box5188_10_gram21_run40 := by decide +kernel

private theorem box5188_10_gram21_run : box5188_10_gram17_right.bind (run row5188Orientation.signs 43 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b26543214230213042103210403165214321213051204210321042935192506260322130) = box5188_10_gram21_run40 :=
  run_from_eq row5188Orientation.signs 8 35 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b26543214230213042103210403165214321213051204210321042935192506260322130 box5188_10_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 27 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b265432142302130421032104031652143212130 box5188_10_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 19 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b2654321 box5188_10_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 11 0x5492506240316521432142305120321090635192536250629132613260324031432142302130 box5188_10_gram21_run24_eq (run_from_eq row5188Orientation.signs 8 3 0x54925062403165214321423051203210906351925362 box5188_10_gram21_run32_eq (box5188_10_gram21_run40_eq)))))

private def box5188_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram21_run40 0 0 2 9 (47045584883690) false).map Grid.toRows)
private def box5188_10_gram21_left : Option (Grid 12) := box5188_10_gram21_leftRows.map Grid.ofRows
private theorem box5188_10_gram21_left_eq : splitChild? row5188Orientation.signs box5188_10_gram21_run40 0 0 2 9 (47045584883690) false = box5188_10_gram21_left := by decide +kernel

private def box5188_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram21_run40 0 0 2 9 (47045584883690) true).map Grid.toRows)
private def box5188_10_gram21_right : Option (Grid 12) := box5188_10_gram21_rightRows.map Grid.ofRows
private theorem box5188_10_gram21_right_eq : splitChild? row5188Orientation.signs box5188_10_gram21_run40 0 0 2 9 (47045584883690) true = box5188_10_gram21_right := by decide +kernel

private def box5188_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_left.bind (run row5188Orientation.signs 8 0x91b2b192b261b165b194b4535492b1526521423053205397b3965192509296329132903240319621432175404230))).map Grid.toRows)
private def box5188_10_gram22_run0 : Option (Grid 12) := box5188_10_gram22_run0Rows.map Grid.ofRows
private theorem box5188_10_gram22_run0_eq : (box5188_10_gram21_left.bind (run row5188Orientation.signs 8 0x91b2b192b261b165b194b4535492b1526521423053205397b3965192509296329132903240319621432175404230)) = box5188_10_gram22_run0 := by decide +kernel

private def box5188_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram22_run0.bind (run row5188Orientation.signs 8 0x91b2b192b261b165b194b4535492b1526521423053205397b39651925092))).map Grid.toRows)
private def box5188_10_gram22_run8 : Option (Grid 12) := box5188_10_gram22_run8Rows.map Grid.ofRows
private theorem box5188_10_gram22_run8_eq : (box5188_10_gram22_run0.bind (run row5188Orientation.signs 8 0x91b2b192b261b165b194b4535492b1526521423053205397b39651925092)) = box5188_10_gram22_run8 := by decide +kernel

private def box5188_10_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram22_run8.bind (run row5188Orientation.signs 7 0x91b2b192b261b165b194b4535492))).map Grid.toRows)
private def box5188_10_gram22_run16 : Option (Grid 12) := box5188_10_gram22_run16Rows.map Grid.ofRows
private theorem box5188_10_gram22_run16_eq : (box5188_10_gram22_run8.bind (run row5188Orientation.signs 7 0x91b2b192b261b165b194b4535492)) = box5188_10_gram22_run16 := by decide +kernel

private theorem box5188_10_gram22_run : box5188_10_gram21_left.bind (run row5188Orientation.signs 23 0x91b2b192b261b165b194b4535492b1526521423053205397b3965192509296329132903240319621432175404230) = box5188_10_gram22_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x91b2b192b261b165b194b4535492b1526521423053205397b3965192509296329132903240319621432175404230 box5188_10_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x91b2b192b261b165b194b4535492b1526521423053205397b39651925092 box5188_10_gram22_run8_eq (box5188_10_gram22_run16_eq))

def box5188_10_gram22 : Tree 12 := .close 23 0x91b2b192b261b165b194b4535492b1526521423053205397b3965192509296329132903240319621432175404230
private theorem box5188_10_gram22_checked : box5188_10_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram22_run (by decide +kernel)

private def box5188_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram21_right.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397b3964293549251929632913296217540))).map Grid.toRows)
private def box5188_10_gram23_run0 : Option (Grid 12) := box5188_10_gram23_run0Rows.map Grid.ofRows
private theorem box5188_10_gram23_run0_eq : (box5188_10_gram21_right.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397b3964293549251929632913296217540)) = box5188_10_gram23_run0 := by decide +kernel

private def box5188_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram23_run0.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397))).map Grid.toRows)
private def box5188_10_gram23_run8 : Option (Grid 12) := box5188_10_gram23_run8Rows.map Grid.ofRows
private theorem box5188_10_gram23_run8_eq : (box5188_10_gram23_run0.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397)) = box5188_10_gram23_run8 := by decide +kernel

private def box5188_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram23_run8.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b365))).map Grid.toRows)
private def box5188_10_gram23_run16 : Option (Grid 12) := box5188_10_gram23_run16Rows.map Grid.ofRows
private theorem box5188_10_gram23_run16_eq : (box5188_10_gram23_run8.bind (run row5188Orientation.signs 8 0xb165b194b453917253627132513253977295b365)) = box5188_10_gram23_run16 := by decide +kernel

private def box5188_10_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram23_run16.bind (run row5188Orientation.signs 2 0xb165b194))).map Grid.toRows)
private def box5188_10_gram23_run24 : Option (Grid 12) := box5188_10_gram23_run24Rows.map Grid.ofRows
private theorem box5188_10_gram23_run24_eq : (box5188_10_gram23_run16.bind (run row5188Orientation.signs 2 0xb165b194)) = box5188_10_gram23_run24 := by decide +kernel

private theorem box5188_10_gram23_run : box5188_10_gram21_right.bind (run row5188Orientation.signs 26 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397b3964293549251929632913296217540) = box5188_10_gram23_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397b3964293549251929632913296217540 box5188_10_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 10 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397 box5188_10_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 2 0xb165b194b453917253627132513253977295b365 box5188_10_gram23_run16_eq (box5188_10_gram23_run24_eq)))

def box5188_10_gram23 : Tree 12 := .close 26 0xb165b194b453917253627132513253977295b36572937543724354926521432175405397b3964293549251929632913296217540
private theorem box5188_10_gram23_checked : box5188_10_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram23_run (by decide +kernel)

def box5188_10_gram21 : Tree 12 := .split 43 0x5492506240316521432142305120321090635192536250629132613260324031432142302130321040314321423021303210b26543214230213042103210403165214321213051204210321042935192506260322130 2 9 (47045584883690) box5188_10_gram22 box5188_10_gram23
private theorem box5188_10_gram21_checked : box5188_10_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram21_run box5188_10_gram21_left_eq box5188_10_gram21_right_eq box5188_10_gram22_checked box5188_10_gram23_checked

def box5188_10_gram17 : Tree 12 := .split 1 0x5397 2 3 (84284520455914) box5188_10_gram18 box5188_10_gram21
private theorem box5188_10_gram17_checked : box5188_10_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram17_run box5188_10_gram17_left_eq box5188_10_gram17_right_eq box5188_10_gram18_checked box5188_10_gram21_checked

private def box5188_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_10_gram24_run0 : Option (Grid 12) := box5188_10_gram24_run0Rows.map Grid.ofRows
private theorem box5188_10_gram24_run0_eq : (box5188_10_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_10_gram24_run0 := by decide +kernel

private theorem box5188_10_gram24_run : box5188_10_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_10_gram24_run0 :=
  box5188_10_gram24_run0_eq

private def box5188_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram24_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram24_left : Option (Grid 12) := box5188_10_gram24_leftRows.map Grid.ofRows
private theorem box5188_10_gram24_left_eq : splitChild? row5188Orientation.signs box5188_10_gram24_run0 0 0 2 3 (84284520455914) false = box5188_10_gram24_left := by decide +kernel

private def box5188_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram24_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram24_right : Option (Grid 12) := box5188_10_gram24_rightRows.map Grid.ofRows
private theorem box5188_10_gram24_right_eq : splitChild? row5188Orientation.signs box5188_10_gram24_run0 0 0 2 3 (84284520455914) true = box5188_10_gram24_right := by decide +kernel

private def box5188_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram24_left.bind (run row5188Orientation.signs 8 0x5062905232616521613021305120603232616130213051945062913290326032326165216130213051206032326161302130506260323261652161305120519421639063506296329132603272302130))).map Grid.toRows)
private def box5188_10_gram25_run0 : Option (Grid 12) := box5188_10_gram25_run0Rows.map Grid.ofRows
private theorem box5188_10_gram25_run0_eq : (box5188_10_gram24_left.bind (run row5188Orientation.signs 8 0x5062905232616521613021305120603232616130213051945062913290326032326165216130213051206032326161302130506260323261652161305120519421639063506296329132603272302130)) = box5188_10_gram25_run0 := by decide +kernel

private def box5188_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_run0.bind (run row5188Orientation.signs 8 0x50629052326165216130213051206032326161302130519450629132903260323261652161302130512060323261613021305062603232616521613051205194))).map Grid.toRows)
private def box5188_10_gram25_run8 : Option (Grid 12) := box5188_10_gram25_run8Rows.map Grid.ofRows
private theorem box5188_10_gram25_run8_eq : (box5188_10_gram25_run0.bind (run row5188Orientation.signs 8 0x50629052326165216130213051206032326161302130519450629132903260323261652161302130512060323261613021305062603232616521613051205194)) = box5188_10_gram25_run8 := by decide +kernel

private def box5188_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_run8.bind (run row5188Orientation.signs 8 0x506290523261652161302130512060323261613021305194506291329032603232616521613021305120603232616130))).map Grid.toRows)
private def box5188_10_gram25_run16 : Option (Grid 12) := box5188_10_gram25_run16Rows.map Grid.ofRows
private theorem box5188_10_gram25_run16_eq : (box5188_10_gram25_run8.bind (run row5188Orientation.signs 8 0x506290523261652161302130512060323261613021305194506291329032603232616521613021305120603232616130)) = box5188_10_gram25_run16 := by decide +kernel

private def box5188_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_run16.bind (run row5188Orientation.signs 8 0x5062905232616521613021305120603232616130213051945062913290326032))).map Grid.toRows)
private def box5188_10_gram25_run24 : Option (Grid 12) := box5188_10_gram25_run24Rows.map Grid.ofRows
private theorem box5188_10_gram25_run24_eq : (box5188_10_gram25_run16.bind (run row5188Orientation.signs 8 0x5062905232616521613021305120603232616130213051945062913290326032)) = box5188_10_gram25_run24 := by decide +kernel

private def box5188_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_run24.bind (run row5188Orientation.signs 8 0x50629052326165216130213051206032))).map Grid.toRows)
private def box5188_10_gram25_run32 : Option (Grid 12) := box5188_10_gram25_run32Rows.map Grid.ofRows
private theorem box5188_10_gram25_run32_eq : (box5188_10_gram25_run24.bind (run row5188Orientation.signs 8 0x50629052326165216130213051206032)) = box5188_10_gram25_run32 := by decide +kernel

private theorem box5188_10_gram25_run : box5188_10_gram24_left.bind (run row5188Orientation.signs 40 0x5062905232616521613021305120603232616130213051945062913290326032326165216130213051206032326161302130506260323261652161305120519421639063506296329132603272302130) = box5188_10_gram25_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x5062905232616521613021305120603232616130213051945062913290326032326165216130213051206032326161302130506260323261652161305120519421639063506296329132603272302130 box5188_10_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x50629052326165216130213051206032326161302130519450629132903260323261652161302130512060323261613021305062603232616521613051205194 box5188_10_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x506290523261652161302130512060323261613021305194506291329032603232616521613021305120603232616130 box5188_10_gram25_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x5062905232616521613021305120603232616130213051945062913290326032 box5188_10_gram25_run24_eq (box5188_10_gram25_run32_eq))))

private def box5188_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram25_run32 0 0 2 9 (47045584883690) false).map Grid.toRows)
private def box5188_10_gram25_left : Option (Grid 12) := box5188_10_gram25_leftRows.map Grid.ofRows
private theorem box5188_10_gram25_left_eq : splitChild? row5188Orientation.signs box5188_10_gram25_run32 0 0 2 9 (47045584883690) false = box5188_10_gram25_left := by decide +kernel

private def box5188_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram25_run32 0 0 2 9 (47045584883690) true).map Grid.toRows)
private def box5188_10_gram25_right : Option (Grid 12) := box5188_10_gram25_rightRows.map Grid.ofRows
private theorem box5188_10_gram25_right_eq : splitChild? row5188Orientation.signs box5188_10_gram25_run32 0 0 2 9 (47045584883690) true = box5188_10_gram25_right := by decide +kernel

private def box5188_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b79353925192509253629652905291329032))).map Grid.toRows)
private def box5188_10_gram26_run0 : Option (Grid 12) := box5188_10_gram26_run0Rows.map Grid.ofRows
private theorem box5188_10_gram26_run0_eq : (box5188_10_gram25_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b79353925192509253629652905291329032)) = box5188_10_gram26_run0 := by decide +kernel

private def box5188_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram26_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b793))).map Grid.toRows)
private def box5188_10_gram26_run8 : Option (Grid 12) := box5188_10_gram26_run8Rows.map Grid.ofRows
private theorem box5188_10_gram26_run8_eq : (box5188_10_gram26_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b793)) = box5188_10_gram26_run8 := by decide +kernel

private def box5188_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram26_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b293))).map Grid.toRows)
private def box5188_10_gram26_run16 : Option (Grid 12) := box5188_10_gram26_run16Rows.map Grid.ofRows
private theorem box5188_10_gram26_run16_eq : (box5188_10_gram26_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b293)) = box5188_10_gram26_run16 := by decide +kernel

private def box5188_10_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram26_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194))).map Grid.toRows)
private def box5188_10_gram26_run24 : Option (Grid 12) := box5188_10_gram26_run24Rows.map Grid.ofRows
private theorem box5188_10_gram26_run24_eq : (box5188_10_gram26_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194)) = box5188_10_gram26_run24 := by decide +kernel

private def box5188_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram26_run24.bind (run row5188Orientation.signs 2 0x21b6b194))).map Grid.toRows)
private def box5188_10_gram26_run32 : Option (Grid 12) := box5188_10_gram26_run32Rows.map Grid.ofRows
private theorem box5188_10_gram26_run32_eq : (box5188_10_gram26_run24.bind (run row5188Orientation.signs 2 0x21b6b194)) = box5188_10_gram26_run32 := by decide +kernel

private theorem box5188_10_gram26_run : box5188_10_gram25_left.bind (run row5188Orientation.signs 34 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b79353925192509253629652905291329032) = box5188_10_gram26_run32 :=
  run_from_eq row5188Orientation.signs 8 26 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b79353925192509253629652905291329032 box5188_10_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 18 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b793 box5188_10_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 10 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b293 box5188_10_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 2 0x21b6b194b293b4515490b470b396b165b065b194 box5188_10_gram26_run24_eq (box5188_10_gram26_run32_eq))))

def box5188_10_gram26 : Tree 12 := .close 34 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b06250629652b29340916521b487b396b195b365b265b79353925192509253629652905291329032
private theorem box5188_10_gram26_checked : box5188_10_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram26_run (by decide +kernel)

private def box5188_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram25_right.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594549342935163724354925362403165214321429351635362652143214270729542957593519253629632913242905120))).map Grid.toRows)
private def box5188_10_gram27_run0 : Option (Grid 12) := box5188_10_gram27_run0Rows.map Grid.ofRows
private theorem box5188_10_gram27_run0_eq : (box5188_10_gram25_right.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594549342935163724354925362403165214321429351635362652143214270729542957593519253629632913242905120)) = box5188_10_gram27_run0 := by decide +kernel

private def box5188_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run0.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163724353627132652143217540729575945493429351637243549253624031652143214293516353626521432142707295))).map Grid.toRows)
private def box5188_10_gram27_run8 : Option (Grid 12) := box5188_10_gram27_run8Rows.map Grid.ofRows
private theorem box5188_10_gram27_run8_eq : (box5188_10_gram27_run0.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163724353627132652143217540729575945493429351637243549253624031652143214293516353626521432142707295)) = box5188_10_gram27_run8 := by decide +kernel

private def box5188_10_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run8.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b49572955493429351637243536271326521432175407295759454934293516372435492536240316521))).map Grid.toRows)
private def box5188_10_gram27_run16 : Option (Grid 12) := box5188_10_gram27_run16Rows.map Grid.ofRows
private theorem box5188_10_gram27_run16_eq : (box5188_10_gram27_run8.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b49572955493429351637243536271326521432175407295759454934293516372435492536240316521)) = box5188_10_gram27_run16 := by decide +kernel

private def box5188_10_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run16.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594))).map Grid.toRows)
private def box5188_10_gram27_run24 : Option (Grid 12) := box5188_10_gram27_run24Rows.map Grid.ofRows
private theorem box5188_10_gram27_run24_eq : (box5188_10_gram27_run16.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594)) = box5188_10_gram27_run24 := by decide +kernel

private def box5188_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run24.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163))).map Grid.toRows)
private def box5188_10_gram27_run32 : Option (Grid 12) := box5188_10_gram27_run32Rows.map Grid.ofRows
private theorem box5188_10_gram27_run32_eq : (box5188_10_gram27_run24.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163)) = box5188_10_gram27_run32 := by decide +kernel

private def box5188_10_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run32.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132))).map Grid.toRows)
private def box5188_10_gram27_run40 : Option (Grid 12) := box5188_10_gram27_run40Rows.map Grid.ofRows
private theorem box5188_10_gram27_run40_eq : (box5188_10_gram27_run32.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132)) = box5188_10_gram27_run40 := by decide +kernel

private def box5188_10_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run40.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321))).map Grid.toRows)
private def box5188_10_gram27_run48 : Option (Grid 12) := box5188_10_gram27_run48Rows.map Grid.ofRows
private theorem box5188_10_gram27_run48_eq : (box5188_10_gram27_run40.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321)) = box5188_10_gram27_run48 := by decide +kernel

private def box5188_10_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run48.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487))).map Grid.toRows)
private def box5188_10_gram27_run56 : Option (Grid 12) := box5188_10_gram27_run56Rows.map Grid.ofRows
private theorem box5188_10_gram27_run56_eq : (box5188_10_gram27_run48.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487)) = box5188_10_gram27_run56 := by decide +kernel

private def box5188_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run56.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b721))).map Grid.toRows)
private def box5188_10_gram27_run64 : Option (Grid 12) := box5188_10_gram27_run64Rows.map Grid.ofRows
private theorem box5188_10_gram27_run64_eq : (box5188_10_gram27_run56.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b721)) = box5188_10_gram27_run64 := by decide +kernel

private def box5188_10_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run64.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521))).map Grid.toRows)
private def box5188_10_gram27_run72 : Option (Grid 12) := box5188_10_gram27_run72Rows.map Grid.ofRows
private theorem box5188_10_gram27_run72_eq : (box5188_10_gram27_run64.bind (run row5188Orientation.signs 8 0x514254614261652151b664b5b165b19464b9b4655493536264526521)) = box5188_10_gram27_run72 := by decide +kernel

private def box5188_10_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram27_run72.bind (run row5188Orientation.signs 6 0x514254614261652151b664b5))).map Grid.toRows)
private def box5188_10_gram27_run80 : Option (Grid 12) := box5188_10_gram27_run80Rows.map Grid.ofRows
private theorem box5188_10_gram27_run80_eq : (box5188_10_gram27_run72.bind (run row5188Orientation.signs 6 0x514254614261652151b664b5)) = box5188_10_gram27_run80 := by decide +kernel

private theorem box5188_10_gram27_run : box5188_10_gram25_right.bind (run row5188Orientation.signs 86 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594549342935163724354925362403165214321429351635362652143214270729542957593519253629632913242905120) = box5188_10_gram27_run80 :=
  run_from_eq row5188Orientation.signs 8 78 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594549342935163724354925362403165214321429351635362652143214270729542957593519253629632913242905120 box5188_10_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 70 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163724353627132652143217540729575945493429351637243549253624031652143214293516353626521432142707295 box5188_10_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 62 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b49572955493429351637243536271326521432175407295759454934293516372435492536240316521 box5188_10_gram27_run16_eq (run_from_eq row5188Orientation.signs 8 54 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594 box5188_10_gram27_run24_eq (run_from_eq row5188Orientation.signs 8 46 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b4957295549342935163 box5188_10_gram27_run32_eq (run_from_eq row5188Orientation.signs 8 38 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132 box5188_10_gram27_run40_eq (run_from_eq row5188Orientation.signs 8 30 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321 box5188_10_gram27_run48_eq (run_from_eq row5188Orientation.signs 8 22 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487 box5188_10_gram27_run56_eq (run_from_eq row5188Orientation.signs 8 14 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b721 box5188_10_gram27_run64_eq (run_from_eq row5188Orientation.signs 8 6 0x514254614261652151b664b5b165b19464b9b4655493536264526521 box5188_10_gram27_run72_eq (box5188_10_gram27_run80_eq))))))))))

def box5188_10_gram27 : Tree 12 := .close 86 0x514254614261652151b664b5b165b19464b9b4655493536264526521432164b9b4875163536296524271b7216521b194516353627132b2616521b487b195b194516372435362b72165214321b495b195b265b1945493516353627132427165214321b495729554934293516372435362713265214321754072957594549342935163724354925362403165214321429351635362652143214270729542957593519253629632913242905120
private theorem box5188_10_gram27_checked : box5188_10_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram27_run (by decide +kernel)

def box5188_10_gram25 : Tree 12 := .split 40 0x5062905232616521613021305120603232616130213051945062913290326032326165216130213051206032326161302130506260323261652161305120519421639063506296329132603272302130 2 9 (47045584883690) box5188_10_gram26 box5188_10_gram27
private theorem box5188_10_gram25_checked : box5188_10_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram25_run box5188_10_gram25_left_eq box5188_10_gram25_right_eq box5188_10_gram26_checked box5188_10_gram27_checked

private def box5188_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram24_right.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210b265506260326521213051203210906351925062963291326032213032102130))).map Grid.toRows)
private def box5188_10_gram28_run0 : Option (Grid 12) := box5188_10_gram28_run0Rows.map Grid.ofRows
private theorem box5188_10_gram28_run0_eq : (box5188_10_gram24_right.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210b265506260326521213051203210906351925062963291326032213032102130)) = box5188_10_gram28_run0 := by decide +kernel

private def box5188_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram28_run0.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210b2655062603265212130512032109063))).map Grid.toRows)
private def box5188_10_gram28_run8 : Option (Grid 12) := box5188_10_gram28_run8Rows.map Grid.ofRows
private theorem box5188_10_gram28_run8_eq : (box5188_10_gram28_run0.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210b2655062603265212130512032109063)) = box5188_10_gram28_run8 := by decide +kernel

private def box5188_10_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram28_run8.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210))).map Grid.toRows)
private def box5188_10_gram28_run16 : Option (Grid 12) := box5188_10_gram28_run16Rows.map Grid.ofRows
private theorem box5188_10_gram28_run16_eq : (box5188_10_gram28_run8.bind (run row5188Orientation.signs 8 0x43214290403143219052613290324251512042103210)) = box5188_10_gram28_run16 := by decide +kernel

private def box5188_10_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram28_run16.bind (run row5188Orientation.signs 3 0x432142904031))).map Grid.toRows)
private def box5188_10_gram28_run24 : Option (Grid 12) := box5188_10_gram28_run24Rows.map Grid.ofRows
private theorem box5188_10_gram28_run24_eq : (box5188_10_gram28_run16.bind (run row5188Orientation.signs 3 0x432142904031)) = box5188_10_gram28_run24 := by decide +kernel

private theorem box5188_10_gram28_run : box5188_10_gram24_right.bind (run row5188Orientation.signs 27 0x43214290403143219052613290324251512042103210b265506260326521213051203210906351925062963291326032213032102130) = box5188_10_gram28_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x43214290403143219052613290324251512042103210b265506260326521213051203210906351925062963291326032213032102130 box5188_10_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x43214290403143219052613290324251512042103210b2655062603265212130512032109063 box5188_10_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x43214290403143219052613290324251512042103210 box5188_10_gram28_run16_eq (box5188_10_gram28_run24_eq)))

private def box5188_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram28_run24 0 0 2 9 (47045584883690) false).map Grid.toRows)
private def box5188_10_gram28_left : Option (Grid 12) := box5188_10_gram28_leftRows.map Grid.ofRows
private theorem box5188_10_gram28_left_eq : splitChild? row5188Orientation.signs box5188_10_gram28_run24 0 0 2 9 (47045584883690) false = box5188_10_gram28_left := by decide +kernel

private def box5188_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram28_run24 0 0 2 9 (47045584883690) true).map Grid.toRows)
private def box5188_10_gram28_right : Option (Grid 12) := box5188_10_gram28_rightRows.map Grid.ofRows
private theorem box5188_10_gram28_right_eq : splitChild? row5188Orientation.signs box5188_10_gram28_run24 0 0 2 9 (47045584883690) true = box5188_10_gram28_right := by decide +kernel

private def box5188_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram28_left.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032))).map Grid.toRows)
private def box5188_10_gram29_run0 : Option (Grid 12) := box5188_10_gram29_run0Rows.map Grid.ofRows
private theorem box5188_10_gram29_run0_eq : (box5188_10_gram28_left.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032)) = box5188_10_gram29_run0 := by decide +kernel

private def box5188_10_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396))).map Grid.toRows)
private def box5188_10_gram29_run8 : Option (Grid 12) := box5188_10_gram29_run8Rows.map Grid.ofRows
private theorem box5188_10_gram29_run8_eq : (box5188_10_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396)) = box5188_10_gram29_run8 := by decide +kernel

private def box5188_10_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram29_run8.bind (run row5188Orientation.signs 5 0xb165b194b45353926152))).map Grid.toRows)
private def box5188_10_gram29_run16 : Option (Grid 12) := box5188_10_gram29_run16Rows.map Grid.ofRows
private theorem box5188_10_gram29_run16_eq : (box5188_10_gram29_run8.bind (run row5188Orientation.signs 5 0xb165b194b45353926152)) = box5188_10_gram29_run16 := by decide +kernel

private theorem box5188_10_gram29_run : box5188_10_gram28_left.bind (run row5188Orientation.signs 21 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032) = box5188_10_gram29_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032 box5188_10_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 5 0xb165b194b453539261529132652143215490429093205320b396 box5188_10_gram29_run8_eq (box5188_10_gram29_run16_eq))

def box5188_10_gram29 : Tree 12 := .close 21 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032
private theorem box5188_10_gram29_checked : box5188_10_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram29_run (by decide +kernel)

private def box5188_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram28_right.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b194539251925092963291329032403143214230))).map Grid.toRows)
private def box5188_10_gram30_run0 : Option (Grid 12) := box5188_10_gram30_run0Rows.map Grid.ofRows
private theorem box5188_10_gram30_run0_eq : (box5188_10_gram28_right.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b194539251925092963291329032403143214230)) = box5188_10_gram30_run0 := by decide +kernel

private def box5188_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram30_run0.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b1945392))).map Grid.toRows)
private def box5188_10_gram30_run8 : Option (Grid 12) := box5188_10_gram30_run8Rows.map Grid.ofRows
private theorem box5188_10_gram30_run8_eq : (box5188_10_gram30_run0.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b1945392)) = box5188_10_gram30_run8 := by decide +kernel

private def box5188_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram30_run8.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152))).map Grid.toRows)
private def box5188_10_gram30_run16 : Option (Grid 12) := box5188_10_gram30_run16Rows.map Grid.ofRows
private theorem box5188_10_gram30_run16_eq : (box5188_10_gram30_run8.bind (run row5188Orientation.signs 8 0x925191b651b661b5b194b451b495b1655493b152)) = box5188_10_gram30_run16 := by decide +kernel

private def box5188_10_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram30_run16.bind (run row5188Orientation.signs 2 0x925191b6))).map Grid.toRows)
private def box5188_10_gram30_run24 : Option (Grid 12) := box5188_10_gram30_run24Rows.map Grid.ofRows
private theorem box5188_10_gram30_run24_eq : (box5188_10_gram30_run16.bind (run row5188Orientation.signs 2 0x925191b6)) = box5188_10_gram30_run24 := by decide +kernel

private theorem box5188_10_gram30_run : box5188_10_gram28_right.bind (run row5188Orientation.signs 26 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b194539251925092963291329032403143214230) = box5188_10_gram30_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b194539251925092963291329032403143214230 box5188_10_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b1945392 box5188_10_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x925191b651b661b5b194b451b495b1655493b152 box5188_10_gram30_run16_eq (box5188_10_gram30_run24_eq)))

def box5188_10_gram30 : Tree 12 := .close 26 0x925191b651b661b5b194b451b495b1655493b152652143215490423053204295b194539251925092963291329032403143214230
private theorem box5188_10_gram30_checked : box5188_10_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram30_run (by decide +kernel)

def box5188_10_gram28 : Tree 12 := .split 27 0x43214290403143219052613290324251512042103210b265506260326521213051203210906351925062963291326032213032102130 2 9 (47045584883690) box5188_10_gram29 box5188_10_gram30
private theorem box5188_10_gram28_checked : box5188_10_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram28_run box5188_10_gram28_left_eq box5188_10_gram28_right_eq box5188_10_gram29_checked box5188_10_gram30_checked

def box5188_10_gram24 : Tree 12 := .split 1 0x5397 2 3 (84284520455914) box5188_10_gram25 box5188_10_gram28
private theorem box5188_10_gram24_checked : box5188_10_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram24_run box5188_10_gram24_left_eq box5188_10_gram24_right_eq box5188_10_gram25_checked box5188_10_gram28_checked

def box5188_10_gram16 : Tree 12 := .split 0 0x0 3 9 (-67316778871386) box5188_10_gram17 box5188_10_gram24
private theorem box5188_10_gram16_checked : box5188_10_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram16_run box5188_10_gram16_left_eq box5188_10_gram16_right_eq box5188_10_gram17_checked box5188_10_gram24_checked

private def box5188_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram15_right.bind (run row5188Orientation.signs 8 0x4210403143214210403143214210403143214210403172954295))).map Grid.toRows)
private def box5188_10_gram31_run0 : Option (Grid 12) := box5188_10_gram31_run0Rows.map Grid.ofRows
private theorem box5188_10_gram31_run0_eq : (box5188_10_gram15_right.bind (run row5188Orientation.signs 8 0x4210403143214210403143214210403143214210403172954295)) = box5188_10_gram31_run0 := by decide +kernel

private def box5188_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram31_run0.bind (run row5188Orientation.signs 5 0x42104031432142104031))).map Grid.toRows)
private def box5188_10_gram31_run8 : Option (Grid 12) := box5188_10_gram31_run8Rows.map Grid.ofRows
private theorem box5188_10_gram31_run8_eq : (box5188_10_gram31_run0.bind (run row5188Orientation.signs 5 0x42104031432142104031)) = box5188_10_gram31_run8 := by decide +kernel

private theorem box5188_10_gram31_run : box5188_10_gram15_right.bind (run row5188Orientation.signs 13 0x4210403143214210403143214210403143214210403172954295) = box5188_10_gram31_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x4210403143214210403143214210403143214210403172954295 box5188_10_gram31_run0_eq (box5188_10_gram31_run8_eq)

private def box5188_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram31_run8 0 0 3 9 (-67316778871386) false).map Grid.toRows)
private def box5188_10_gram31_left : Option (Grid 12) := box5188_10_gram31_leftRows.map Grid.ofRows
private theorem box5188_10_gram31_left_eq : splitChild? row5188Orientation.signs box5188_10_gram31_run8 0 0 3 9 (-67316778871386) false = box5188_10_gram31_left := by decide +kernel

private def box5188_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram31_run8 0 0 3 9 (-67316778871386) true).map Grid.toRows)
private def box5188_10_gram31_right : Option (Grid 12) := box5188_10_gram31_rightRows.map Grid.ofRows
private theorem box5188_10_gram31_right_eq : splitChild? row5188Orientation.signs box5188_10_gram31_run8 0 0 3 9 (-67316778871386) true = box5188_10_gram31_right := by decide +kernel

private def box5188_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram31_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_10_gram32_run0 : Option (Grid 12) := box5188_10_gram32_run0Rows.map Grid.ofRows
private theorem box5188_10_gram32_run0_eq : (box5188_10_gram31_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_10_gram32_run0 := by decide +kernel

private theorem box5188_10_gram32_run : box5188_10_gram31_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_10_gram32_run0 :=
  box5188_10_gram32_run0_eq

private def box5188_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram32_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram32_left : Option (Grid 12) := box5188_10_gram32_leftRows.map Grid.ofRows
private theorem box5188_10_gram32_left_eq : splitChild? row5188Orientation.signs box5188_10_gram32_run0 0 0 2 3 (84284520455914) false = box5188_10_gram32_left := by decide +kernel

private def box5188_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram32_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram32_right : Option (Grid 12) := box5188_10_gram32_rightRows.map Grid.ofRows
private theorem box5188_10_gram32_right_eq : splitChild? row5188Orientation.signs box5188_10_gram32_run0 0 0 2 3 (84284520455914) true = box5188_10_gram32_right := by decide +kernel

private def box5188_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram32_left.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b2977243603232614031432142102163403143217230))).map Grid.toRows)
private def box5188_10_gram33_run0 : Option (Grid 12) := box5188_10_gram33_run0Rows.map Grid.ofRows
private theorem box5188_10_gram33_run0_eq : (box5188_10_gram32_left.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b2977243603232614031432142102163403143217230)) = box5188_10_gram33_run0 := by decide +kernel

private def box5188_10_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram33_run0.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b29772436032))).map Grid.toRows)
private def box5188_10_gram33_run8 : Option (Grid 12) := box5188_10_gram33_run8Rows.map Grid.ofRows
private theorem box5188_10_gram33_run8_eq : (box5188_10_gram33_run0.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b29772436032)) = box5188_10_gram33_run8 := by decide +kernel

private def box5188_10_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram33_run8.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b26032))).map Grid.toRows)
private def box5188_10_gram33_run16 : Option (Grid 12) := box5188_10_gram33_run16Rows.map Grid.ofRows
private theorem box5188_10_gram33_run16_eq : (box5188_10_gram33_run8.bind (run row5188Orientation.signs 8 0x9273729572937540549250624031432142302130724365b26032)) = box5188_10_gram33_run16 := by decide +kernel

private def box5188_10_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram33_run16.bind (run row5188Orientation.signs 5 0x92737295729375405492))).map Grid.toRows)
private def box5188_10_gram33_run24 : Option (Grid 12) := box5188_10_gram33_run24Rows.map Grid.ofRows
private theorem box5188_10_gram33_run24_eq : (box5188_10_gram33_run16.bind (run row5188Orientation.signs 5 0x92737295729375405492)) = box5188_10_gram33_run24 := by decide +kernel

private theorem box5188_10_gram33_run : box5188_10_gram32_left.bind (run row5188Orientation.signs 29 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b2977243603232614031432142102163403143217230) = box5188_10_gram33_run24 :=
  run_from_eq row5188Orientation.signs 8 21 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b2977243603232614031432142102163403143217230 box5188_10_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 13 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b29772436032 box5188_10_gram33_run8_eq (run_from_eq row5188Orientation.signs 8 5 0x9273729572937540549250624031432142302130724365b26032 box5188_10_gram33_run16_eq (box5188_10_gram33_run24_eq)))

def box5188_10_gram33 : Tree 12 := .close 29 0x9273729572937540549250624031432142302130724365b2603232614031432142706130b2977243603232614031432142102163403143217230
private theorem box5188_10_gram33_checked : box5188_10_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram33_run (by decide +kernel)

private def box5188_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram32_right.bind (run row5188Orientation.signs 8 0x72957293927375435392937253626521729572937543724354925192536291426521432142302130512032105192506291326032403143212130421032102130))).map Grid.toRows)
private def box5188_10_gram34_run0 : Option (Grid 12) := box5188_10_gram34_run0Rows.map Grid.ofRows
private theorem box5188_10_gram34_run0_eq : (box5188_10_gram32_right.bind (run row5188Orientation.signs 8 0x72957293927375435392937253626521729572937543724354925192536291426521432142302130512032105192506291326032403143212130421032102130)) = box5188_10_gram34_run0 := by decide +kernel

private def box5188_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram34_run0.bind (run row5188Orientation.signs 8 0x729572939273754353929372536265217295729375437243549251925362914265214321423021305120321051925062))).map Grid.toRows)
private def box5188_10_gram34_run8 : Option (Grid 12) := box5188_10_gram34_run8Rows.map Grid.ofRows
private theorem box5188_10_gram34_run8_eq : (box5188_10_gram34_run0.bind (run row5188Orientation.signs 8 0x729572939273754353929372536265217295729375437243549251925362914265214321423021305120321051925062)) = box5188_10_gram34_run8 := by decide +kernel

private def box5188_10_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram34_run8.bind (run row5188Orientation.signs 8 0x7295729392737543539293725362652172957293754372435492519253629142))).map Grid.toRows)
private def box5188_10_gram34_run16 : Option (Grid 12) := box5188_10_gram34_run16Rows.map Grid.ofRows
private theorem box5188_10_gram34_run16_eq : (box5188_10_gram34_run8.bind (run row5188Orientation.signs 8 0x7295729392737543539293725362652172957293754372435492519253629142)) = box5188_10_gram34_run16 := by decide +kernel

private def box5188_10_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram34_run16.bind (run row5188Orientation.signs 8 0x72957293927375435392937253626521))).map Grid.toRows)
private def box5188_10_gram34_run24 : Option (Grid 12) := box5188_10_gram34_run24Rows.map Grid.ofRows
private theorem box5188_10_gram34_run24_eq : (box5188_10_gram34_run16.bind (run row5188Orientation.signs 8 0x72957293927375435392937253626521)) = box5188_10_gram34_run24 := by decide +kernel

private theorem box5188_10_gram34_run : box5188_10_gram32_right.bind (run row5188Orientation.signs 32 0x72957293927375435392937253626521729572937543724354925192536291426521432142302130512032105192506291326032403143212130421032102130) = box5188_10_gram34_run24 :=
  run_from_eq row5188Orientation.signs 8 24 0x72957293927375435392937253626521729572937543724354925192536291426521432142302130512032105192506291326032403143212130421032102130 box5188_10_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 16 0x729572939273754353929372536265217295729375437243549251925362914265214321423021305120321051925062 box5188_10_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 8 0x7295729392737543539293725362652172957293754372435492519253629142 box5188_10_gram34_run16_eq (box5188_10_gram34_run24_eq)))

def box5188_10_gram34 : Tree 12 := .close 32 0x72957293927375435392937253626521729572937543724354925192536291426521432142302130512032105192506291326032403143212130421032102130
private theorem box5188_10_gram34_checked : box5188_10_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram34_run (by decide +kernel)

def box5188_10_gram32 : Tree 12 := .split 1 0x5397 2 3 (84284520455914) box5188_10_gram33 box5188_10_gram34
private theorem box5188_10_gram32_checked : box5188_10_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram32_run box5188_10_gram32_left_eq box5188_10_gram32_right_eq box5188_10_gram33_checked box5188_10_gram34_checked

private def box5188_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram31_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_10_gram35_run0 : Option (Grid 12) := box5188_10_gram35_run0Rows.map Grid.ofRows
private theorem box5188_10_gram35_run0_eq : (box5188_10_gram31_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_10_gram35_run0 := by decide +kernel

private theorem box5188_10_gram35_run : box5188_10_gram31_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_10_gram35_run0 :=
  box5188_10_gram35_run0_eq

private def box5188_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram35_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram35_left : Option (Grid 12) := box5188_10_gram35_leftRows.map Grid.ofRows
private theorem box5188_10_gram35_left_eq : splitChild? row5188Orientation.signs box5188_10_gram35_run0 0 0 2 3 (84284520455914) false = box5188_10_gram35_left := by decide +kernel

private def box5188_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram35_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram35_right : Option (Grid 12) := box5188_10_gram35_rightRows.map Grid.ofRows
private theorem box5188_10_gram35_right_eq : splitChild? row5188Orientation.signs box5188_10_gram35_run0 0 0 2 3 (84284520455914) true = box5188_10_gram35_right := by decide +kernel

private def box5188_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram35_left.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032326140314321613021304293536260323261652143216130512042105194216350629632913260323261403143212130))).map Grid.toRows)
private def box5188_10_gram36_run0 : Option (Grid 12) := box5188_10_gram36_run0Rows.map Grid.ofRows
private theorem box5188_10_gram36_run0_eq : (box5188_10_gram35_left.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032326140314321613021304293536260323261652143216130512042105194216350629632913260323261403143212130)) = box5188_10_gram36_run0 := by decide +kernel

private def box5188_10_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run0.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b49572957594549372435492539260323261403143216130213042935362603232616521432161305120421051942163))).map Grid.toRows)
private def box5188_10_gram36_run8 : Option (Grid 12) := box5188_10_gram36_run8Rows.map Grid.ofRows
private theorem box5188_10_gram36_run8_eq : (box5188_10_gram36_run0.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b49572957594549372435492539260323261403143216130213042935362603232616521432161305120421051942163)) = box5188_10_gram36_run8 := by decide +kernel

private def box5188_10_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run8.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b495729575945493724354925392603232614031432161302130429353626032))).map Grid.toRows)
private def box5188_10_gram36_run16 : Option (Grid 12) := box5188_10_gram36_run16Rows.map Grid.ofRows
private theorem box5188_10_gram36_run16_eq : (box5188_10_gram36_run8.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b495729575945493724354925392603232614031432161302130429353626032)) = box5188_10_gram36_run16 := by decide +kernel

private def box5188_10_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run16.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032))).map Grid.toRows)
private def box5188_10_gram36_run24 : Option (Grid 12) := box5188_10_gram36_run24Rows.map Grid.ofRows
private theorem box5188_10_gram36_run24_eq : (box5188_10_gram36_run16.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032)) = box5188_10_gram36_run24 := by decide +kernel

private def box5188_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run24.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130))).map Grid.toRows)
private def box5188_10_gram36_run32 : Option (Grid 12) := box5188_10_gram36_run32Rows.map Grid.ofRows
private theorem box5188_10_gram36_run32_eq : (box5188_10_gram36_run24.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130)) = box5188_10_gram36_run32 := by decide +kernel

private def box5188_10_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run32.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b1945374549375437243539243725062))).map Grid.toRows)
private def box5188_10_gram36_run40 : Option (Grid 12) := box5188_10_gram36_run40Rows.map Grid.ofRows
private theorem box5188_10_gram36_run40_eq : (box5188_10_gram36_run32.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b1945374549375437243539243725062)) = box5188_10_gram36_run40 := by decide +kernel

private def box5188_10_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run40.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394))).map Grid.toRows)
private def box5188_10_gram36_run48 : Option (Grid 12) := box5188_10_gram36_run48Rows.map Grid.ofRows
private theorem box5188_10_gram36_run48_eq : (box5188_10_gram36_run40.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394)) = box5188_10_gram36_run48 := by decide +kernel

private def box5188_10_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run48.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b15271425142713251324271))).map Grid.toRows)
private def box5188_10_gram36_run56 : Option (Grid 12) := box5188_10_gram36_run56Rows.map Grid.ofRows
private theorem box5188_10_gram36_run56_eq : (box5188_10_gram36_run48.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b063519243729172b15271425142713251324271)) = box5188_10_gram36_run56 := by decide +kernel

private def box5188_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run56.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b0635192))).map Grid.toRows)
private def box5188_10_gram36_run64 : Option (Grid 12) := box5188_10_gram36_run64Rows.map Grid.ofRows
private theorem box5188_10_gram36_run64_eq : (box5188_10_gram36_run56.bind (run row5188Orientation.signs 8 0xb261b251b1705174b154b0545493b0635192)) = box5188_10_gram36_run64 := by decide +kernel

private def box5188_10_gram36_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram36_run64.bind (run row5188Orientation.signs 1 0xb261))).map Grid.toRows)
private def box5188_10_gram36_run72 : Option (Grid 12) := box5188_10_gram36_run72Rows.map Grid.ofRows
private theorem box5188_10_gram36_run72_eq : (box5188_10_gram36_run64.bind (run row5188Orientation.signs 1 0xb261)) = box5188_10_gram36_run72 := by decide +kernel

private theorem box5188_10_gram36_run : box5188_10_gram35_left.bind (run row5188Orientation.signs 73 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032326140314321613021304293536260323261652143216130512042105194216350629632913260323261403143212130) = box5188_10_gram36_run72 :=
  run_from_eq row5188Orientation.signs 8 65 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032326140314321613021304293536260323261652143216130512042105194216350629632913260323261403143212130 box5188_10_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 57 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b49572957594549372435492539260323261403143216130213042935362603232616521432161305120421051942163 box5188_10_gram36_run8_eq (run_from_eq row5188Orientation.signs 8 49 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b495729575945493724354925392603232614031432161302130429353626032 box5188_10_gram36_run16_eq (run_from_eq row5188Orientation.signs 8 41 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032 box5188_10_gram36_run24_eq (run_from_eq row5188Orientation.signs 8 33 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130 box5188_10_gram36_run32_eq (run_from_eq row5188Orientation.signs 8 25 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b1945374549375437243539243725062 box5188_10_gram36_run40_eq (run_from_eq row5188Orientation.signs 8 17 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394 box5188_10_gram36_run48_eq (run_from_eq row5188Orientation.signs 8 9 0xb261b251b1705174b154b0545493b063519243729172b15271425142713251324271 box5188_10_gram36_run56_eq (run_from_eq row5188Orientation.signs 8 1 0xb261b251b1705174b154b0545493b0635192 box5188_10_gram36_run64_eq (box5188_10_gram36_run72_eq)))))))))

def box5188_10_gram36 : Tree 12 := .close 73 0xb261b251b1705174b154b0545493b063519243729172b152714251427132513242714071326161302130b3967295b265b394b194537454937543724353924372506271427132603232614321427061302130b4957295759454937243549253926032326140314321613021304293536260323261652143216130512042105194216350629632913260323261403143212130
private theorem box5188_10_gram36_checked : box5188_10_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram36_run (by decide +kernel)

private def box5188_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram35_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192403196214321423021305320512032105092506291329032603240314321213042103210906360324031962143212130))).map Grid.toRows)
private def box5188_10_gram37_run0 : Option (Grid 12) := box5188_10_gram37_run0Rows.map Grid.ofRows
private theorem box5188_10_gram37_run0_eq : (box5188_10_gram35_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192403196214321423021305320512032105092506291329032603240314321213042103210906360324031962143212130)) = box5188_10_gram37_run0 := by decide +kernel

private def box5188_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b49554935492539251924031962143214230213053205120321050925062913290326032403143212130))).map Grid.toRows)
private def box5188_10_gram37_run8 : Option (Grid 12) := box5188_10_gram37_run8Rows.map Grid.ofRows
private theorem box5188_10_gram37_run8_eq : (box5188_10_gram37_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b49554935492539251924031962143214230213053205120321050925062913290326032403143212130)) = box5188_10_gram37_run8 := by decide +kernel

private def box5188_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run8.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b495549354925392519240319621432142302130532051203210))).map Grid.toRows)
private def box5188_10_gram37_run16 : Option (Grid 12) := box5188_10_gram37_run16Rows.map Grid.ofRows
private theorem box5188_10_gram37_run16_eq : (box5188_10_gram37_run8.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b495549354925392519240319621432142302130532051203210)) = box5188_10_gram37_run16 := by decide +kernel

private def box5188_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run16.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192))).map Grid.toRows)
private def box5188_10_gram37_run24 : Option (Grid 12) := box5188_10_gram37_run24Rows.map Grid.ofRows
private theorem box5188_10_gram37_run24_eq : (box5188_10_gram37_run16.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192)) = box5188_10_gram37_run24 := by decide +kernel

private def box5188_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run24.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b1945374507475437243704351925062514291326132603240324031652143214230))).map Grid.toRows)
private def box5188_10_gram37_run32 : Option (Grid 12) := box5188_10_gram37_run32Rows.map Grid.ofRows
private theorem box5188_10_gram37_run32_eq : (box5188_10_gram37_run24.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b1945374507475437243704351925062514291326132603240324031652143214230)) = box5188_10_gram37_run32 := by decide +kernel

private def box5188_10_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run32.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b19453745074754372437043519250625142))).map Grid.toRows)
private def box5188_10_gram37_run40 : Option (Grid 12) := box5188_10_gram37_run40Rows.map Grid.ofRows
private theorem box5188_10_gram37_run40_eq : (box5188_10_gram37_run32.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b19453745074754372437043519250625142)) = box5188_10_gram37_run40 := by decide +kernel

private def box5188_10_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run40.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194))).map Grid.toRows)
private def box5188_10_gram37_run48 : Option (Grid 12) := box5188_10_gram37_run48Rows.map Grid.ofRows
private theorem box5188_10_gram37_run48_eq : (box5188_10_gram37_run40.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194)) = box5188_10_gram37_run48 := by decide +kernel

private def box5188_10_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run48.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b2616521))).map Grid.toRows)
private def box5188_10_gram37_run56 : Option (Grid 12) := box5188_10_gram37_run56Rows.map Grid.ofRows
private theorem box5188_10_gram37_run56_eq : (box5188_10_gram37_run48.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b2616521)) = box5188_10_gram37_run56 := by decide +kernel

private def box5188_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run56.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b2637592))).map Grid.toRows)
private def box5188_10_gram37_run64 : Option (Grid 12) := box5188_10_gram37_run64Rows.map Grid.ofRows
private theorem box5188_10_gram37_run64_eq : (box5188_10_gram37_run56.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655174b1545493b2637592)) = box5188_10_gram37_run64 := by decide +kernel

private def box5188_10_gram37_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram37_run64.bind (run row5188Orientation.signs 1 0xb541))).map Grid.toRows)
private def box5188_10_gram37_run72 : Option (Grid 12) := box5188_10_gram37_run72Rows.map Grid.ofRows
private theorem box5188_10_gram37_run72_eq : (box5188_10_gram37_run64.bind (run row5188Orientation.signs 1 0xb541)) = box5188_10_gram37_run72 := by decide +kernel

private theorem box5188_10_gram37_run : box5188_10_gram35_right.bind (run row5188Orientation.signs 73 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192403196214321423021305320512032105092506291329032603240314321213042103210906360324031962143212130) = box5188_10_gram37_run72 :=
  run_from_eq row5188Orientation.signs 8 65 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192403196214321423021305320512032105092506291329032603240314321213042103210906360324031962143212130 box5188_10_gram37_run0_eq (run_from_eq row5188Orientation.signs 8 57 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b49554935492539251924031962143214230213053205120321050925062913290326032403143212130 box5188_10_gram37_run8_eq (run_from_eq row5188Orientation.signs 8 49 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b495549354925392519240319621432142302130532051203210 box5188_10_gram37_run16_eq (run_from_eq row5188Orientation.signs 8 41 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192 box5188_10_gram37_run24_eq (run_from_eq row5188Orientation.signs 8 33 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b1945374507475437243704351925062514291326132603240324031652143214230 box5188_10_gram37_run32_eq (run_from_eq row5188Orientation.signs 8 25 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b19453745074754372437043519250625142 box5188_10_gram37_run40_eq (run_from_eq row5188Orientation.signs 8 17 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194 box5188_10_gram37_run48_eq (run_from_eq row5188Orientation.signs 8 9 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b2616521 box5188_10_gram37_run56_eq (run_from_eq row5188Orientation.signs 8 1 0xb541b52151b6b1655174b1545493b2637592 box5188_10_gram37_run64_eq (box5188_10_gram37_run72_eq)))))))))

def box5188_10_gram37 : Tree 12 := .close 73 0xb541b52151b6b1655174b1545493b263759251929172b152714271325132b261652143214230532032107295b265b394b194537450747543724370435192506251429132613260324032403165214321423021303210b396b4955493549253925192403196214321423021305320512032105092506291329032603240314321213042103210906360324031962143212130
private theorem box5188_10_gram37_checked : box5188_10_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram37_run (by decide +kernel)

def box5188_10_gram35 : Tree 12 := .split 1 0x5397 2 3 (84284520455914) box5188_10_gram36 box5188_10_gram37
private theorem box5188_10_gram35_checked : box5188_10_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram35_run box5188_10_gram35_left_eq box5188_10_gram35_right_eq box5188_10_gram36_checked box5188_10_gram37_checked

def box5188_10_gram31 : Tree 12 := .split 13 0x4210403143214210403143214210403143214210403172954295 3 9 (-67316778871386) box5188_10_gram32 box5188_10_gram35
private theorem box5188_10_gram31_checked : box5188_10_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram31_run box5188_10_gram31_left_eq box5188_10_gram31_right_eq box5188_10_gram32_checked box5188_10_gram35_checked

def box5188_10_gram15 : Tree 12 := .split 0 0x0 2 9 (69685450903131) box5188_10_gram16 box5188_10_gram31
theorem box5188_10_gram15_checked : box5188_10_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram15_run box5188_10_gram15_left_eq box5188_10_gram15_right_eq box5188_10_gram16_checked box5188_10_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

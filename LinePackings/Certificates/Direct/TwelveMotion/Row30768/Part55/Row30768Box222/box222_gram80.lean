module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

/-! # Motion replay on coherence interval 222
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box222_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram70_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box222_gram80_run0 : Option (Grid 12) := box222_gram80_run0Rows.map Grid.ofRows
private theorem box222_gram80_run0_eq : (box222_gram70_right.bind (run (encodedSigns sides) 1 0x9853)) = box222_gram80_run0 := by decide +kernel

private theorem box222_gram80_run : box222_gram70_right.bind (run (encodedSigns sides) 1 0x9853) = box222_gram80_run0 :=
  box222_gram80_run0_eq

private def box222_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram80_run0 0 0 1 3 (91895425760440) false).map Grid.toRows)
private def box222_gram80_left : Option (Grid 12) := box222_gram80_leftRows.map Grid.ofRows
private theorem box222_gram80_left_eq : splitChild? (encodedSigns sides) box222_gram80_run0 0 0 1 3 (91895425760440) false = box222_gram80_left := by decide +kernel

private def box222_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram80_run0 0 0 1 3 (91895425760440) true).map Grid.toRows)
private def box222_gram80_right : Option (Grid 12) := box222_gram80_rightRows.map Grid.ofRows
private theorem box222_gram80_right_eq : splitChild? (encodedSigns sides) box222_gram80_run0 0 0 1 3 (91895425760440) true = box222_gram80_right := by decide +kernel

private def box222_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box222_gram81_run0 : Option (Grid 12) := box222_gram81_run0Rows.map Grid.ofRows
private theorem box222_gram81_run0_eq : (box222_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box222_gram81_run0 := by decide +kernel

private theorem box222_gram81_run : box222_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box222_gram81_run0 :=
  box222_gram81_run0_eq

private def box222_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram81_run0 0 0 3 5 (-81800772851992) false).map Grid.toRows)
private def box222_gram81_left : Option (Grid 12) := box222_gram81_leftRows.map Grid.ofRows
private theorem box222_gram81_left_eq : splitChild? (encodedSigns sides) box222_gram81_run0 0 0 3 5 (-81800772851992) false = box222_gram81_left := by decide +kernel

private def box222_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram81_run0 0 0 3 5 (-81800772851992) true).map Grid.toRows)
private def box222_gram81_right : Option (Grid 12) := box222_gram81_rightRows.map Grid.ofRows
private theorem box222_gram81_right_eq : splitChild? (encodedSigns sides) box222_gram81_run0 0 0 3 5 (-81800772851992) true = box222_gram81_right := by decide +kernel

private def box222_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram81_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153))).map Grid.toRows)
private def box222_gram82_run0 : Option (Grid 12) := box222_gram82_run0Rows.map Grid.ofRows
private theorem box222_gram82_run0_eq : (box222_gram81_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153)) = box222_gram82_run0 := by decide +kernel

private theorem box222_gram82_run : box222_gram81_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153) = box222_gram82_run0 :=
  box222_gram82_run0_eq

private def box222_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram82_run0 0 0 1 3 (81295206559342) false).map Grid.toRows)
private def box222_gram82_left : Option (Grid 12) := box222_gram82_leftRows.map Grid.ofRows
private theorem box222_gram82_left_eq : splitChild? (encodedSigns sides) box222_gram82_run0 0 0 1 3 (81295206559342) false = box222_gram82_left := by decide +kernel

private def box222_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram82_run0 0 0 1 3 (81295206559342) true).map Grid.toRows)
private def box222_gram82_right : Option (Grid 12) := box222_gram82_rightRows.map Grid.ofRows
private theorem box222_gram82_right_eq : splitChild? (encodedSigns sides) box222_gram82_run0 0 0 1 3 (81295206559342) true = box222_gram82_right := by decide +kernel

private def box222_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram82_left.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a68195908391538053a04343516431503140316310))).map Grid.toRows)
private def box222_gram83_run0 : Option (Grid 12) := box222_gram83_run0Rows.map Grid.ofRows
private theorem box222_gram83_run0_eq : (box222_gram82_left.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a68195908391538053a04343516431503140316310)) = box222_gram83_run0 := by decide +kernel

private def box222_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram83_run0.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a681959083))).map Grid.toRows)
private def box222_gram83_run8 : Option (Grid 12) := box222_gram83_run8Rows.map Grid.ofRows
private theorem box222_gram83_run8_eq : (box222_gram83_run0.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a681959083)) = box222_gram83_run8 := by decide +kernel

private def box222_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram83_run8.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a4))).map Grid.toRows)
private def box222_gram83_run16 : Option (Grid 12) := box222_gram83_run16Rows.map Grid.ofRows
private theorem box222_gram83_run16_eq : (box222_gram83_run8.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a4)) = box222_gram83_run16 := by decide +kernel

private def box222_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram83_run16.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a471549173))).map Grid.toRows)
private def box222_gram83_run24 : Option (Grid 12) := box222_gram83_run24Rows.map Grid.ofRows
private theorem box222_gram83_run24_eq : (box222_gram83_run16.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a471549173)) = box222_gram83_run24 := by decide +kernel

private def box222_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram83_run24.bind (run (encodedSigns sides) 8 0x70414031713043a673a4715440737082873175316431))).map Grid.toRows)
private def box222_gram83_run32 : Option (Grid 12) := box222_gram83_run32Rows.map Grid.ofRows
private theorem box222_gram83_run32_eq : (box222_gram83_run24.bind (run (encodedSigns sides) 8 0x70414031713043a673a4715440737082873175316431)) = box222_gram83_run32 := by decide +kernel

private def box222_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram83_run32.bind (run (encodedSigns sides) 3 0x704140317130))).map Grid.toRows)
private def box222_gram83_run40 : Option (Grid 12) := box222_gram83_run40Rows.map Grid.ofRows
private theorem box222_gram83_run40_eq : (box222_gram83_run32.bind (run (encodedSigns sides) 3 0x704140317130)) = box222_gram83_run40 := by decide +kernel

private theorem box222_gram83_run : box222_gram82_left.bind (run (encodedSigns sides) 43 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a68195908391538053a04343516431503140316310) = box222_gram83_run40 :=
  run_from_eq (encodedSigns sides) 8 35 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a68195908391538053a04343516431503140316310 box222_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 27 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a681959083 box222_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 19 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a4 box222_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 11 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a471549173 box222_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 3 0x70414031713043a673a4715440737082873175316431 box222_gram83_run32_eq (box222_gram83_run40_eq)))))

def box222_gram83 : Tree 12 := .close 43 0x70414031713043a673a47154407370828731753164317540731043a6819573a463a4715491737082873175316431403143a673a463a47394715464317590a75043a68195908391538053a04343516431503140316310
private theorem box222_gram83_checked : box222_gram83.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram82_left = true :=
  Tree.checkToFrom_close_eq box222_gram83_run (by decide +kernel)

private def box222_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram82_right.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153a0538053638143516431503173106310))).map Grid.toRows)
private def box222_gram84_run0 : Option (Grid 12) := box222_gram84_run0Rows.map Grid.ofRows
private theorem box222_gram84_run0_eq : (box222_gram82_right.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153a0538053638143516431503173106310)) = box222_gram84_run0 := by decide +kernel

private def box222_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run0.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153))).map Grid.toRows)
private def box222_gram84_run8 : Option (Grid 12) := box222_gram84_run8Rows.map Grid.ofRows
private theorem box222_gram84_run8_eq : (box222_gram84_run0.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153)) = box222_gram84_run8 := by decide +kernel

private def box222_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run8.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a4))).map Grid.toRows)
private def box222_gram84_run16 : Option (Grid 12) := box222_gram84_run16Rows.map Grid.ofRows
private theorem box222_gram84_run16_eq : (box222_gram84_run8.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a4)) = box222_gram84_run16 := by decide +kernel

private def box222_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run16.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a6))).map Grid.toRows)
private def box222_gram84_run24 : Option (Grid 12) := box222_gram84_run24Rows.map Grid.ofRows
private theorem box222_gram84_run24_eq : (box222_gram84_run16.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a6)) = box222_gram84_run24 := by decide +kernel

private def box222_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run24.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154))).map Grid.toRows)
private def box222_gram84_run32 : Option (Grid 12) := box222_gram84_run32Rows.map Grid.ofRows
private theorem box222_gram84_run32_eq : (box222_gram84_run24.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154)) = box222_gram84_run32 := by decide +kernel

private def box222_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run32.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a95370827310715487937062))).map Grid.toRows)
private def box222_gram84_run40 : Option (Grid 12) := box222_gram84_run40Rows.map Grid.ofRows
private theorem box222_gram84_run40_eq : (box222_gram84_run32.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574a7938793a95370827310715487937062)) = box222_gram84_run40 := by decide +kernel

private def box222_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run40.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574))).map Grid.toRows)
private def box222_gram84_run48 : Option (Grid 12) := box222_gram84_run48Rows.map Grid.ofRows
private theorem box222_gram84_run48_eq : (box222_gram84_run40.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540409773a4a574)) = box222_gram84_run48 := by decide +kernel

private def box222_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram84_run48.bind (run (encodedSigns sides) 3 0x74a3a7937310))).map Grid.toRows)
private def box222_gram84_run56 : Option (Grid 12) := box222_gram84_run56Rows.map Grid.ofRows
private theorem box222_gram84_run56_eq : (box222_gram84_run48.bind (run (encodedSigns sides) 3 0x74a3a7937310)) = box222_gram84_run56 := by decide +kernel

private theorem box222_gram84_run : box222_gram82_right.bind (run (encodedSigns sides) 59 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153a0538053638143516431503173106310) = box222_gram84_run56 :=
  run_from_eq (encodedSigns sides) 8 51 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153a0538053638143516431503173106310 box222_gram84_run0_eq (run_from_eq (encodedSigns sides) 8 43 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153 box222_gram84_run8_eq (run_from_eq (encodedSigns sides) 8 35 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a4 box222_gram84_run16_eq (run_from_eq (encodedSigns sides) 8 27 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a6 box222_gram84_run24_eq (run_from_eq (encodedSigns sides) 8 19 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154 box222_gram84_run32_eq (run_from_eq (encodedSigns sides) 8 11 0x74a3a79373107154a953708275907540409773a4a574a7938793a95370827310715487937062 box222_gram84_run40_eq (run_from_eq (encodedSigns sides) 8 3 0x74a3a79373107154a953708275907540409773a4a574 box222_gram84_run48_eq (box222_gram84_run56_eq)))))))

def box222_gram84 : Tree 12 := .close 59 0x74a3a79373107154a953708275907540409773a4a574a7938793a953708273107154879370627631759094507540731043a673a47154708287316431403175907540731043a673a47082873164316031403143a673a47154638164317590a75043a690838153a0538053638143516431503173106310
private theorem box222_gram84_checked : box222_gram84.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram82_right = true :=
  Tree.checkToFrom_close_eq box222_gram84_run (by decide +kernel)

def box222_gram82 : Tree 12 := .split 6 0x43a663816431918398538153 1 3 (81295206559342) box222_gram83 box222_gram84
private theorem box222_gram82_checked : box222_gram82.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram81_left = true :=
  Tree.checkToFrom_split_eq box222_gram82_run box222_gram82_left_eq box222_gram82_right_eq box222_gram83_checked box222_gram84_checked

private def box222_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram81_right.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a7509183908398538153a053805343515031))).map Grid.toRows)
private def box222_gram85_run0 : Option (Grid 12) := box222_gram85_run0Rows.map Grid.ofRows
private theorem box222_gram85_run0_eq : (box222_gram81_right.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a7509183908398538153a053805343515031)) = box222_gram85_run0 := by decide +kernel

private def box222_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run0.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a750))).map Grid.toRows)
private def box222_gram85_run8 : Option (Grid 12) := box222_gram85_run8Rows.map Grid.ofRows
private theorem box222_gram85_run8_eq : (box222_gram85_run0.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a750)) = box222_gram85_run8 := by decide +kernel

private def box222_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run8.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381))).map Grid.toRows)
private def box222_gram85_run16 : Option (Grid 12) := box222_gram85_run16Rows.map Grid.ofRows
private theorem box222_gram85_run16_eq : (box222_gram85_run8.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381)) = box222_gram85_run16 := by decide +kernel

private def box222_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run16.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a4))).map Grid.toRows)
private def box222_gram85_run24 : Option (Grid 12) := box222_gram85_run24Rows.map Grid.ofRows
private theorem box222_gram85_run24_eq : (box222_gram85_run16.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a4)) = box222_gram85_run24 := by decide +kernel

private def box222_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run24.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6))).map Grid.toRows)
private def box222_gram85_run32 : Option (Grid 12) := box222_gram85_run32Rows.map Grid.ofRows
private theorem box222_gram85_run32_eq : (box222_gram85_run24.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6)) = box222_gram85_run32 := by decide +kernel

private def box222_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run32.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a4))).map Grid.toRows)
private def box222_gram85_run40 : Option (Grid 12) := box222_gram85_run40Rows.map Grid.ofRows
private theorem box222_gram85_run40_eq : (box222_gram85_run32.bind (run (encodedSigns sides) 8 0x43a68195643143a673a463a47154917375316431731043a673a4)) = box222_gram85_run40 := by decide +kernel

private def box222_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_run40.bind (run (encodedSigns sides) 5 0x43a68195643143a673a4))).map Grid.toRows)
private def box222_gram85_run48 : Option (Grid 12) := box222_gram85_run48Rows.map Grid.ofRows
private theorem box222_gram85_run48_eq : (box222_gram85_run40.bind (run (encodedSigns sides) 5 0x43a68195643143a673a4)) = box222_gram85_run48 := by decide +kernel

private theorem box222_gram85_run : box222_gram81_right.bind (run (encodedSigns sides) 53 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a7509183908398538153a053805343515031) = box222_gram85_run48 :=
  run_from_eq (encodedSigns sides) 8 45 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a7509183908398538153a053805343515031 box222_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 37 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a750 box222_gram85_run8_eq (run_from_eq (encodedSigns sides) 8 29 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381 box222_gram85_run16_eq (run_from_eq (encodedSigns sides) 8 21 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a4 box222_gram85_run24_eq (run_from_eq (encodedSigns sides) 8 13 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6 box222_gram85_run32_eq (run_from_eq (encodedSigns sides) 8 5 0x43a68195643143a673a463a47154917375316431731043a673a4 box222_gram85_run40_eq (box222_gram85_run48_eq))))))

private def box222_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram85_run48 0 0 1 3 (81295206559342) false).map Grid.toRows)
private def box222_gram85_left : Option (Grid 12) := box222_gram85_leftRows.map Grid.ofRows
private theorem box222_gram85_left_eq : splitChild? (encodedSigns sides) box222_gram85_run48 0 0 1 3 (81295206559342) false = box222_gram85_left := by decide +kernel

private def box222_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram85_run48 0 0 1 3 (81295206559342) true).map Grid.toRows)
private def box222_gram85_right : Option (Grid 12) := box222_gram85_rightRows.map Grid.ofRows
private theorem box222_gram85_right_eq : splitChild? (encodedSigns sides) box222_gram85_run48 0 0 1 3 (81295206559342) true = box222_gram85_right := by decide +kernel

private def box222_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_left.bind (run (encodedSigns sides) 8 0x70537543708253415041873140317130731043a6819573a47154917391538053708243515041873175316431803140316310))).map Grid.toRows)
private def box222_gram86_run0 : Option (Grid 12) := box222_gram86_run0Rows.map Grid.ofRows
private theorem box222_gram86_run0_eq : (box222_gram85_left.bind (run (encodedSigns sides) 8 0x70537543708253415041873140317130731043a6819573a47154917391538053708243515041873175316431803140316310)) = box222_gram86_run0 := by decide +kernel

private def box222_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram86_run0.bind (run (encodedSigns sides) 8 0x70537543708253415041873140317130731043a6819573a471549173915380537082))).map Grid.toRows)
private def box222_gram86_run8 : Option (Grid 12) := box222_gram86_run8Rows.map Grid.ofRows
private theorem box222_gram86_run8_eq : (box222_gram86_run0.bind (run (encodedSigns sides) 8 0x70537543708253415041873140317130731043a6819573a471549173915380537082)) = box222_gram86_run8 := by decide +kernel

private def box222_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram86_run8.bind (run (encodedSigns sides) 8 0x705375437082534150418731403171307310))).map Grid.toRows)
private def box222_gram86_run16 : Option (Grid 12) := box222_gram86_run16Rows.map Grid.ofRows
private theorem box222_gram86_run16_eq : (box222_gram86_run8.bind (run (encodedSigns sides) 8 0x705375437082534150418731403171307310)) = box222_gram86_run16 := by decide +kernel

private def box222_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram86_run16.bind (run (encodedSigns sides) 1 0x7053))).map Grid.toRows)
private def box222_gram86_run24 : Option (Grid 12) := box222_gram86_run24Rows.map Grid.ofRows
private theorem box222_gram86_run24_eq : (box222_gram86_run16.bind (run (encodedSigns sides) 1 0x7053)) = box222_gram86_run24 := by decide +kernel

private theorem box222_gram86_run : box222_gram85_left.bind (run (encodedSigns sides) 25 0x70537543708253415041873140317130731043a6819573a47154917391538053708243515041873175316431803140316310) = box222_gram86_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x70537543708253415041873140317130731043a6819573a47154917391538053708243515041873175316431803140316310 box222_gram86_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x70537543708253415041873140317130731043a6819573a471549173915380537082 box222_gram86_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x705375437082534150418731403171307310 box222_gram86_run16_eq (box222_gram86_run24_eq)))

def box222_gram86 : Tree 12 := .close 25 0x70537543708253415041873140317130731043a6819573a47154917391538053708243515041873175316431803140316310
private theorem box222_gram86_checked : box222_gram86.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram85_left = true :=
  Tree.checkToFrom_close_eq box222_gram86_run (by decide +kernel)

private def box222_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram85_right.bind (run (encodedSigns sides) 8 0xa0744073a043708287314031731043a6819573a47154917391538053435175316431503173106310))).map Grid.toRows)
private def box222_gram87_run0 : Option (Grid 12) := box222_gram87_run0Rows.map Grid.ofRows
private theorem box222_gram87_run0_eq : (box222_gram85_right.bind (run (encodedSigns sides) 8 0xa0744073a043708287314031731043a6819573a47154917391538053435175316431503173106310)) = box222_gram87_run0 := by decide +kernel

private def box222_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram87_run0.bind (run (encodedSigns sides) 8 0xa0744073a043708287314031731043a6819573a471549173))).map Grid.toRows)
private def box222_gram87_run8 : Option (Grid 12) := box222_gram87_run8Rows.map Grid.ofRows
private theorem box222_gram87_run8_eq : (box222_gram87_run0.bind (run (encodedSigns sides) 8 0xa0744073a043708287314031731043a6819573a471549173)) = box222_gram87_run8 := by decide +kernel

private def box222_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram87_run8.bind (run (encodedSigns sides) 4 0xa0744073a0437082))).map Grid.toRows)
private def box222_gram87_run16 : Option (Grid 12) := box222_gram87_run16Rows.map Grid.ofRows
private theorem box222_gram87_run16_eq : (box222_gram87_run8.bind (run (encodedSigns sides) 4 0xa0744073a0437082)) = box222_gram87_run16 := by decide +kernel

private theorem box222_gram87_run : box222_gram85_right.bind (run (encodedSigns sides) 20 0xa0744073a043708287314031731043a6819573a47154917391538053435175316431503173106310) = box222_gram87_run16 :=
  run_from_eq (encodedSigns sides) 8 12 0xa0744073a043708287314031731043a6819573a47154917391538053435175316431503173106310 box222_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 4 0xa0744073a043708287314031731043a6819573a471549173 box222_gram87_run8_eq (box222_gram87_run16_eq))

def box222_gram87 : Tree 12 := .close 20 0xa0744073a043708287314031731043a6819573a47154917391538053435175316431503173106310
private theorem box222_gram87_checked : box222_gram87.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram85_right = true :=
  Tree.checkToFrom_close_eq box222_gram87_run (by decide +kernel)

def box222_gram85 : Tree 12 := .split 53 0x43a68195643143a673a463a47154917375316431731043a673a463a471547082873175316431731043a6819573a463a471547531643143a663a491736431731043a673a4643143a66381643143a681959153638164317590a7509183908398538153a053805343515031 1 3 (81295206559342) box222_gram86 box222_gram87
private theorem box222_gram85_checked : box222_gram85.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram81_right = true :=
  Tree.checkToFrom_split_eq box222_gram85_run box222_gram85_left_eq box222_gram85_right_eq box222_gram86_checked box222_gram87_checked

def box222_gram81 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81800772851992) box222_gram82 box222_gram85
private theorem box222_gram81_checked : box222_gram81.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram80_left = true :=
  Tree.checkToFrom_split_eq box222_gram81_run box222_gram81_left_eq box222_gram81_right_eq box222_gram82_checked box222_gram85_checked

private def box222_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box222_gram88_run0 : Option (Grid 12) := box222_gram88_run0Rows.map Grid.ofRows
private theorem box222_gram88_run0_eq : (box222_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box222_gram88_run0 := by decide +kernel

private def box222_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram88_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box222_gram88_run8 : Option (Grid 12) := box222_gram88_run8Rows.map Grid.ofRows
private theorem box222_gram88_run8_eq : (box222_gram88_run0.bind (run (encodedSigns sides) 1 0x6381)) = box222_gram88_run8 := by decide +kernel

private theorem box222_gram88_run : box222_gram80_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box222_gram88_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box222_gram88_run0_eq (box222_gram88_run8_eq)

private def box222_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram88_run8 0 0 3 5 (-81800772851992) false).map Grid.toRows)
private def box222_gram88_left : Option (Grid 12) := box222_gram88_leftRows.map Grid.ofRows
private theorem box222_gram88_left_eq : splitChild? (encodedSigns sides) box222_gram88_run8 0 0 3 5 (-81800772851992) false = box222_gram88_left := by decide +kernel

private def box222_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram88_run8 0 0 3 5 (-81800772851992) true).map Grid.toRows)
private def box222_gram88_right : Option (Grid 12) := box222_gram88_rightRows.map Grid.ofRows
private theorem box222_gram88_right_eq : splitChild? (encodedSigns sides) box222_gram88_run8 0 0 3 5 (-81800772851992) true = box222_gram88_right := by decide +kernel

private def box222_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box222_gram89_run0 : Option (Grid 12) := box222_gram89_run0Rows.map Grid.ofRows
private theorem box222_gram89_run0_eq : (box222_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531)) = box222_gram89_run0 := by decide +kernel

private def box222_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893))).map Grid.toRows)
private def box222_gram89_run8 : Option (Grid 12) := box222_gram89_run8Rows.map Grid.ofRows
private theorem box222_gram89_run8_eq : (box222_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893)) = box222_gram89_run8 := by decide +kernel

private def box222_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750))).map Grid.toRows)
private def box222_gram89_run16 : Option (Grid 12) := box222_gram89_run16Rows.map Grid.ofRows
private theorem box222_gram89_run16_eq : (box222_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750)) = box222_gram89_run16 := by decide +kernel

private theorem box222_gram89_run : box222_gram88_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531) = box222_gram89_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 box222_gram89_run0_eq (run_from_eq (encodedSigns sides) 8 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893 box222_gram89_run8_eq (box222_gram89_run16_eq))

private def box222_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram89_run16 0 0 1 3 (102495644961538) false).map Grid.toRows)
private def box222_gram89_left : Option (Grid 12) := box222_gram89_leftRows.map Grid.ofRows
private theorem box222_gram89_left_eq : splitChild? (encodedSigns sides) box222_gram89_run16 0 0 1 3 (102495644961538) false = box222_gram89_left := by decide +kernel

private def box222_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram89_run16 0 0 1 3 (102495644961538) true).map Grid.toRows)
private def box222_gram89_right : Option (Grid 12) := box222_gram89_rightRows.map Grid.ofRows
private theorem box222_gram89_right_eq : splitChild? (encodedSigns sides) box222_gram89_run16 0 0 1 3 (102495644961538) true = box222_gram89_right := by decide +kernel

private def box222_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram89_left.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a481637643706250616451435186317631653140316310))).map Grid.toRows)
private def box222_gram90_run0 : Option (Grid 12) := box222_gram90_run0Rows.map Grid.ofRows
private theorem box222_gram90_run0_eq : (box222_gram89_left.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a481637643706250616451435186317631653140316310)) = box222_gram90_run0 := by decide +kernel

private def box222_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run0.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a4816376437062))).map Grid.toRows)
private def box222_gram90_run8 : Option (Grid 12) := box222_gram90_run8Rows.map Grid.ofRows
private theorem box222_gram90_run8_eq : (box222_gram90_run0.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a4816376437062)) = box222_gram90_run8 := by decide +kernel

private def box222_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run8.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031))).map Grid.toRows)
private def box222_gram90_run16 : Option (Grid 12) := box222_gram90_run16Rows.map Grid.ofRows
private theorem box222_gram90_run16_eq : (box222_gram90_run8.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031)) = box222_gram90_run16 := by decide +kernel

private def box222_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run16.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a73176316031759094507540))).map Grid.toRows)
private def box222_gram90_run24 : Option (Grid 12) := box222_gram90_run24Rows.map Grid.ofRows
private theorem box222_gram90_run24_eq : (box222_gram90_run16.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a73176316031759094507540)) = box222_gram90_run24 := by decide +kernel

private def box222_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run24.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154))).map Grid.toRows)
private def box222_gram90_run32 : Option (Grid 12) := box222_gram90_run32Rows.map Grid.ofRows
private theorem box222_gram90_run32_eq : (box222_gram90_run24.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154)) = box222_gram90_run32 := by decide +kernel

private def box222_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run32.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a95370627631))).map Grid.toRows)
private def box222_gram90_run40 : Option (Grid 12) := box222_gram90_run40Rows.map Grid.ofRows
private theorem box222_gram90_run40_eq : (box222_gram90_run32.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a95370627631)) = box222_gram90_run40 := by decide +kernel

private def box222_gram90_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run40.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310))).map Grid.toRows)
private def box222_gram90_run48 : Option (Grid 12) := box222_gram90_run48Rows.map Grid.ofRows
private theorem box222_gram90_run48_eq : (box222_gram90_run40.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310)) = box222_gram90_run48 := by decide +kernel

private def box222_gram90_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram90_run48.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b7715497a3))).map Grid.toRows)
private def box222_gram90_run56 : Option (Grid 12) := box222_gram90_run56Rows.map Grid.ofRows
private theorem box222_gram90_run56_eq : (box222_gram90_run48.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b7715497a3)) = box222_gram90_run56 := by decide +kernel

private theorem box222_gram90_run : box222_gram89_left.bind (run (encodedSigns sides) 62 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a481637643706250616451435186317631653140316310) = box222_gram90_run56 :=
  run_from_eq (encodedSigns sides) 8 54 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a481637643706250616451435186317631653140316310 box222_gram90_run0_eq (run_from_eq (encodedSigns sides) 8 46 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a4816376437062 box222_gram90_run8_eq (run_from_eq (encodedSigns sides) 8 38 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031 box222_gram90_run16_eq (run_from_eq (encodedSigns sides) 8 30 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a73176316031759094507540 box222_gram90_run24_eq (run_from_eq (encodedSigns sides) 8 22 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154 box222_gram90_run32_eq (run_from_eq (encodedSigns sides) 8 14 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a95370627631 box222_gram90_run40_eq (run_from_eq (encodedSigns sides) 8 6 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310 box222_gram90_run48_eq (box222_gram90_run56_eq)))))))

def box222_gram90 : Tree 12 := .close 62 0x731073bab3a9a9b7715497a3a793a953706276317590975075407310409773a5a5747154a793a953706276317590945075407310409773a5a574715470625061a7317631603175909450754073104097715465837062638176314031759094507540a18673a481637643706250616451435186317631653140316310
private theorem box222_gram90_checked : box222_gram90.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram89_left = true :=
  Tree.checkToFrom_close_eq box222_gram90_run (by decide +kernel)

private def box222_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box222_gram91_run0 : Option (Grid 12) := box222_gram91_run0Rows.map Grid.ofRows
private theorem box222_gram91_run0_eq : (box222_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box222_gram91_run0 := by decide +kernel

private theorem box222_gram91_run : box222_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box222_gram91_run0 :=
  box222_gram91_run0_eq

def box222_gram91 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box222_gram91_checked : box222_gram91.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram89_right = true :=
  Tree.checkToFrom_close_eq box222_gram91_run (by decide +kernel)

def box222_gram89 : Tree 12 := .split 24 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 1 3 (102495644961538) box222_gram90 box222_gram91
private theorem box222_gram89_checked : box222_gram89.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram88_left = true :=
  Tree.checkToFrom_split_eq box222_gram89_run box222_gram89_left_eq box222_gram89_right_eq box222_gram90_checked box222_gram91_checked

private def box222_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram88_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box222_gram92_run0 : Option (Grid 12) := box222_gram92_run0Rows.map Grid.ofRows
private theorem box222_gram92_run0_eq : (box222_gram88_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box222_gram92_run0 := by decide +kernel

private theorem box222_gram92_run : box222_gram88_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box222_gram92_run0 :=
  box222_gram92_run0_eq

private def box222_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram92_run0 0 0 1 3 (102495644961538) false).map Grid.toRows)
private def box222_gram92_left : Option (Grid 12) := box222_gram92_leftRows.map Grid.ofRows
private theorem box222_gram92_left_eq : splitChild? (encodedSigns sides) box222_gram92_run0 0 0 1 3 (102495644961538) false = box222_gram92_left := by decide +kernel

private def box222_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram92_run0 0 0 1 3 (102495644961538) true).map Grid.toRows)
private def box222_gram92_right : Option (Grid 12) := box222_gram92_rightRows.map Grid.ofRows
private theorem box222_gram92_right_eq : splitChild? (encodedSigns sides) box222_gram92_run0 0 0 1 3 (102495644961538) true = box222_gram92_right := by decide +kernel

private def box222_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram92_left.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a4908380536451435165316031503140316310))).map Grid.toRows)
private def box222_gram93_run0 : Option (Grid 12) := box222_gram93_run0Rows.map Grid.ofRows
private theorem box222_gram93_run0_eq : (box222_gram92_left.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a4908380536451435165316031503140316310)) = box222_gram93_run0 := by decide +kernel

private def box222_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram93_run0.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a49083))).map Grid.toRows)
private def box222_gram93_run8 : Option (Grid 12) := box222_gram93_run8Rows.map Grid.ofRows
private theorem box222_gram93_run8_eq : (box222_gram93_run0.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a49083)) = box222_gram93_run8 := by decide +kernel

private def box222_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram93_run8.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a0437062))).map Grid.toRows)
private def box222_gram93_run16 : Option (Grid 12) := box222_gram93_run16Rows.map Grid.ofRows
private theorem box222_gram93_run16_eq : (box222_gram93_run8.bind (run (encodedSigns sides) 8 0x731073a471547062763175907540762043a673a470a4a0747643a0437062)) = box222_gram93_run16 := by decide +kernel

private def box222_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram93_run16.bind (run (encodedSigns sides) 7 0x731073a471547062763175907540))).map Grid.toRows)
private def box222_gram93_run24 : Option (Grid 12) := box222_gram93_run24Rows.map Grid.ofRows
private theorem box222_gram93_run24_eq : (box222_gram93_run16.bind (run (encodedSigns sides) 7 0x731073a471547062763175907540)) = box222_gram93_run24 := by decide +kernel

private theorem box222_gram93_run : box222_gram92_left.bind (run (encodedSigns sides) 31 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a4908380536451435165316031503140316310) = box222_gram93_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a4908380536451435165316031503140316310 box222_gram93_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a49083 box222_gram93_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x731073a471547062763175907540762043a673a470a4a0747643a0437062 box222_gram93_run16_eq (box222_gram93_run24_eq)))

def box222_gram93 : Tree 12 := .close 31 0x731073a471547062763175907540762043a673a470a4a0747643a04370627631643140317350754043a673a4908380536451435165316031503140316310
private theorem box222_gram93_checked : box222_gram93.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram92_left = true :=
  Tree.checkToFrom_close_eq box222_gram93_run (by decide +kernel)

private def box222_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box222_gram94_run0 : Option (Grid 12) := box222_gram94_run0Rows.map Grid.ofRows
private theorem box222_gram94_run0_eq : (box222_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box222_gram94_run0 := by decide +kernel

private theorem box222_gram94_run : box222_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box222_gram94_run0 :=
  box222_gram94_run0_eq

def box222_gram94 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box222_gram94_checked : box222_gram94.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram92_right = true :=
  Tree.checkToFrom_close_eq box222_gram94_run (by decide +kernel)

def box222_gram92 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102495644961538) box222_gram93 box222_gram94
private theorem box222_gram92_checked : box222_gram92.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram88_right = true :=
  Tree.checkToFrom_split_eq box222_gram92_run box222_gram92_left_eq box222_gram92_right_eq box222_gram93_checked box222_gram94_checked

def box222_gram88 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81800772851992) box222_gram89 box222_gram92
private theorem box222_gram88_checked : box222_gram88.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram80_right = true :=
  Tree.checkToFrom_split_eq box222_gram88_run box222_gram88_left_eq box222_gram88_right_eq box222_gram89_checked box222_gram92_checked

def box222_gram80 : Tree 12 := .split 1 0x9853 1 3 (91895425760440) box222_gram81 box222_gram88
theorem box222_gram80_checked : box222_gram80.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram70_right = true :=
  Tree.checkToFrom_split_eq box222_gram80_run box222_gram80_left_eq box222_gram80_right_eq box222_gram81_checked box222_gram88_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

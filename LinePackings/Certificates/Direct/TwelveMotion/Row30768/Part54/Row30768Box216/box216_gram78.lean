module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

/-! # Motion replay on coherence interval 216
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box216_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram68_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box216_gram78_run0 : Option (Grid 12) := box216_gram78_run0Rows.map Grid.ofRows
private theorem box216_gram78_run0_eq : (box216_gram68_right.bind (run (encodedSigns sides) 1 0x9853)) = box216_gram78_run0 := by decide +kernel

private theorem box216_gram78_run : box216_gram68_right.bind (run (encodedSigns sides) 1 0x9853) = box216_gram78_run0 :=
  box216_gram78_run0_eq

private def box216_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram78_run0 0 0 1 3 (91772712626507) false).map Grid.toRows)
private def box216_gram78_left : Option (Grid 12) := box216_gram78_leftRows.map Grid.ofRows
private theorem box216_gram78_left_eq : splitChild? (encodedSigns sides) box216_gram78_run0 0 0 1 3 (91772712626507) false = box216_gram78_left := by decide +kernel

private def box216_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram78_run0 0 0 1 3 (91772712626507) true).map Grid.toRows)
private def box216_gram78_right : Option (Grid 12) := box216_gram78_rightRows.map Grid.ofRows
private theorem box216_gram78_right_eq : splitChild? (encodedSigns sides) box216_gram78_run0 0 0 1 3 (91772712626507) true = box216_gram78_right := by decide +kernel

private def box216_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box216_gram79_run0 : Option (Grid 12) := box216_gram79_run0Rows.map Grid.ofRows
private theorem box216_gram79_run0_eq : (box216_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box216_gram79_run0 := by decide +kernel

private theorem box216_gram79_run : box216_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box216_gram79_run0 :=
  box216_gram79_run0_eq

private def box216_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram79_run0 0 0 3 5 (-81744722980277) false).map Grid.toRows)
private def box216_gram79_left : Option (Grid 12) := box216_gram79_leftRows.map Grid.ofRows
private theorem box216_gram79_left_eq : splitChild? (encodedSigns sides) box216_gram79_run0 0 0 3 5 (-81744722980277) false = box216_gram79_left := by decide +kernel

private def box216_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram79_run0 0 0 3 5 (-81744722980277) true).map Grid.toRows)
private def box216_gram79_right : Option (Grid 12) := box216_gram79_rightRows.map Grid.ofRows
private theorem box216_gram79_right_eq : splitChild? (encodedSigns sides) box216_gram79_run0 0 0 3 5 (-81744722980277) true = box216_gram79_right := by decide +kernel

private def box216_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6a750638175909183908398538153a05380535031))).map Grid.toRows)
private def box216_gram80_run0 : Option (Grid 12) := box216_gram80_run0Rows.map Grid.ofRows
private theorem box216_gram80_run0_eq : (box216_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6a750638175909183908398538153a05380535031)) = box216_gram80_run0 := by decide +kernel

private def box216_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram80_run0.bind (run (encodedSigns sides) 7 0x43a6643143a6643143a6a7506381))).map Grid.toRows)
private def box216_gram80_run8 : Option (Grid 12) := box216_gram80_run8Rows.map Grid.ofRows
private theorem box216_gram80_run8_eq : (box216_gram80_run0.bind (run (encodedSigns sides) 7 0x43a6643143a6643143a6a7506381)) = box216_gram80_run8 := by decide +kernel

private theorem box216_gram80_run : box216_gram79_left.bind (run (encodedSigns sides) 15 0x43a6643143a6643143a6a750638175909183908398538153a05380535031) = box216_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x43a6643143a6643143a6a750638175909183908398538153a05380535031 box216_gram80_run0_eq (box216_gram80_run8_eq)

private def box216_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram80_run8 0 0 1 3 (81126019094305) false).map Grid.toRows)
private def box216_gram80_left : Option (Grid 12) := box216_gram80_leftRows.map Grid.ofRows
private theorem box216_gram80_left_eq : splitChild? (encodedSigns sides) box216_gram80_run8 0 0 1 3 (81126019094305) false = box216_gram80_left := by decide +kernel

private def box216_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram80_run8 0 0 1 3 (81126019094305) true).map Grid.toRows)
private def box216_gram80_right : Option (Grid 12) := box216_gram80_rightRows.map Grid.ofRows
private theorem box216_gram80_right_eq : splitChild? (encodedSigns sides) box216_gram80_run8 0 0 1 3 (81126019094305) true = box216_gram80_right := by decide +kernel

private def box216_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram80_left.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a463a47394915380534351643150316310))).map Grid.toRows)
private def box216_gram81_run0 : Option (Grid 12) := box216_gram81_run0Rows.map Grid.ofRows
private theorem box216_gram81_run0_eq : (box216_gram80_left.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a463a47394915380534351643150316310)) = box216_gram81_run0 := by decide +kernel

private def box216_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram81_run0.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a4))).map Grid.toRows)
private def box216_gram81_run8 : Option (Grid 12) := box216_gram81_run8Rows.map Grid.ofRows
private theorem box216_gram81_run8_eq : (box216_gram81_run0.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a4)) = box216_gram81_run8 := by decide +kernel

private def box216_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram81_run8.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082))).map Grid.toRows)
private def box216_gram81_run16 : Option (Grid 12) := box216_gram81_run16Rows.map Grid.ofRows
private theorem box216_gram81_run16_eq : (box216_gram81_run8.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731753164317540731043a673a471547082)) = box216_gram81_run16 := by decide +kernel

private def box216_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram81_run16.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731))).map Grid.toRows)
private def box216_gram81_run24 : Option (Grid 12) := box216_gram81_run24Rows.map Grid.ofRows
private theorem box216_gram81_run24_eq : (box216_gram81_run16.bind (run (encodedSigns sides) 8 0x70414031713043a673a47154407370828731)) = box216_gram81_run24 := by decide +kernel

private def box216_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram81_run24.bind (run (encodedSigns sides) 1 0x7041))).map Grid.toRows)
private def box216_gram81_run32 : Option (Grid 12) := box216_gram81_run32Rows.map Grid.ofRows
private theorem box216_gram81_run32_eq : (box216_gram81_run24.bind (run (encodedSigns sides) 1 0x7041)) = box216_gram81_run32 := by decide +kernel

private theorem box216_gram81_run : box216_gram80_left.bind (run (encodedSigns sides) 33 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a463a47394915380534351643150316310) = box216_gram81_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a463a47394915380534351643150316310 box216_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a4 box216_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x70414031713043a673a47154407370828731753164317540731043a673a471547082 box216_gram81_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x70414031713043a673a47154407370828731 box216_gram81_run24_eq (box216_gram81_run32_eq))))

def box216_gram81 : Tree 12 := .close 33 0x70414031713043a673a47154407370828731753164317540731043a673a471547082a731873175316431403143a6819573a463a47394915380534351643150316310
private theorem box216_gram81_checked : box216_gram81.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram80_left = true :=
  Tree.checkToFrom_close_eq box216_gram81_run (by decide +kernel)

private def box216_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a4908381538053638143516431503173106310))).map Grid.toRows)
private def box216_gram82_run0 : Option (Grid 12) := box216_gram82_run0Rows.map Grid.ofRows
private theorem box216_gram82_run0_eq : (box216_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a4908381538053638143516431503173106310)) = box216_gram82_run0 := by decide +kernel

private def box216_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a49083))).map Grid.toRows)
private def box216_gram82_run8 : Option (Grid 12) := box216_gram82_run8Rows.map Grid.ofRows
private theorem box216_gram82_run8_eq : (box216_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a49083)) = box216_gram82_run8 := by decide +kernel

private def box216_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a47154))).map Grid.toRows)
private def box216_gram82_run16 : Option (Grid 12) := box216_gram82_run16Rows.map Grid.ofRows
private theorem box216_gram82_run16_eq : (box216_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a47154)) = box216_gram82_run16 := by decide +kernel

private def box216_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a4715470828731))).map Grid.toRows)
private def box216_gram82_run24 : Option (Grid 12) := box216_gram82_run24Rows.map Grid.ofRows
private theorem box216_gram82_run24_eq : (box216_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a4715470828731)) = box216_gram82_run24 := by decide +kernel

private def box216_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram82_run24.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a95370827540879370828731))).map Grid.toRows)
private def box216_gram82_run32 : Option (Grid 12) := box216_gram82_run32Rows.map Grid.ofRows
private theorem box216_gram82_run32_eq : (box216_gram82_run24.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154a793a95370827540879370828731)) = box216_gram82_run32 := by decide +kernel

private def box216_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram82_run32.bind (run (encodedSigns sides) 6 0x74a3a793a953731073a4a574))).map Grid.toRows)
private def box216_gram82_run40 : Option (Grid 12) := box216_gram82_run40Rows.map Grid.ofRows
private theorem box216_gram82_run40_eq : (box216_gram82_run32.bind (run (encodedSigns sides) 6 0x74a3a793a953731073a4a574)) = box216_gram82_run40 := by decide +kernel

private theorem box216_gram82_run : box216_gram80_right.bind (run (encodedSigns sides) 46 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a4908381538053638143516431503173106310) = box216_gram82_run40 :=
  run_from_eq (encodedSigns sides) 8 38 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a4908381538053638143516431503173106310 box216_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 30 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a49083 box216_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 22 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a47154 box216_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 14 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a4715470828731 box216_gram82_run24_eq (run_from_eq (encodedSigns sides) 8 6 0x74a3a793a953731073a4a5747154a793a95370827540879370828731 box216_gram82_run32_eq (box216_gram82_run40_eq)))))

def box216_gram82 : Tree 12 := .close 46 0x74a3a793a953731073a4a5747154a793a9537082754087937082873140317590731043a673a471547082873164317590a7507540731043a673a471547082873164314031759043a673a4908381538053638143516431503173106310
private theorem box216_gram82_checked : box216_gram82.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram80_right = true :=
  Tree.checkToFrom_close_eq box216_gram82_run (by decide +kernel)

def box216_gram80 : Tree 12 := .split 15 0x43a6643143a6643143a6a750638175909183908398538153a05380535031 1 3 (81126019094305) box216_gram81 box216_gram82
private theorem box216_gram80_checked : box216_gram80.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram79_left = true :=
  Tree.checkToFrom_split_eq box216_gram80_run box216_gram80_left_eq box216_gram80_right_eq box216_gram81_checked box216_gram82_checked

private def box216_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram79_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a6739491536381643191839083a953985381538053a14343515031))).map Grid.toRows)
private def box216_gram83_run0 : Option (Grid 12) := box216_gram83_run0Rows.map Grid.ofRows
private theorem box216_gram83_run0_eq : (box216_gram79_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a6739491536381643191839083a953985381538053a14343515031)) = box216_gram83_run0 := by decide +kernel

private def box216_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a673949153638164319183))).map Grid.toRows)
private def box216_gram83_run8 : Option (Grid 12) := box216_gram83_run8Rows.map Grid.ofRows
private theorem box216_gram83_run8_eq : (box216_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a673949153638164319183)) = box216_gram83_run8 := by decide +kernel

private def box216_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a6))).map Grid.toRows)
private def box216_gram83_run16 : Option (Grid 12) := box216_gram83_run16Rows.map Grid.ofRows
private theorem box216_gram83_run16_eq : (box216_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a6)) = box216_gram83_run16 := by decide +kernel

private def box216_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a7316431))).map Grid.toRows)
private def box216_gram83_run24 : Option (Grid 12) := box216_gram83_run24Rows.map Grid.ofRows
private theorem box216_gram83_run24_eq : (box216_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a7316431)) = box216_gram83_run24 := by decide +kernel

private def box216_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a471547531))).map Grid.toRows)
private def box216_gram83_run32 : Option (Grid 12) := box216_gram83_run32Rows.map Grid.ofRows
private theorem box216_gram83_run32_eq : (box216_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a471547531)) = box216_gram83_run32 := by decide +kernel

private def box216_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a49173805370825041))).map Grid.toRows)
private def box216_gram83_run40 : Option (Grid 12) := box216_gram83_run40Rows.map Grid.ofRows
private theorem box216_gram83_run40_eq : (box216_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a49173805370825041)) = box216_gram83_run40 := by decide +kernel

private def box216_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run40.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a66431))).map Grid.toRows)
private def box216_gram83_run48 : Option (Grid 12) := box216_gram83_run48Rows.map Grid.ofRows
private theorem box216_gram83_run48_eq : (box216_gram83_run40.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a66431)) = box216_gram83_run48 := by decide +kernel

private def box216_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run48.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a47154917380537082))).map Grid.toRows)
private def box216_gram83_run56 : Option (Grid 12) := box216_gram83_run56Rows.map Grid.ofRows
private theorem box216_gram83_run56_eq : (box216_gram83_run48.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a47154917380537082)) = box216_gram83_run56 := by decide +kernel

private def box216_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run56.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a793805375437082504187317531643140317310))).map Grid.toRows)
private def box216_gram83_run64 : Option (Grid 12) := box216_gram83_run64Rows.map Grid.ofRows
private theorem box216_gram83_run64_eq : (box216_gram83_run56.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a793805375437082504187317531643140317310)) = box216_gram83_run64 := by decide +kernel

private def box216_gram83_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run64.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a7938053))).map Grid.toRows)
private def box216_gram83_run72 : Option (Grid 12) := box216_gram83_run72Rows.map Grid.ofRows
private theorem box216_gram83_run72_eq : (box216_gram83_run64.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a7938053)) = box216_gram83_run72 := by decide +kernel

private def box216_gram83_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run72.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491737543708287317531))).map Grid.toRows)
private def box216_gram83_run80 : Option (Grid 12) := box216_gram83_run80Rows.map Grid.ofRows
private theorem box216_gram83_run80_eq : (box216_gram83_run72.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491737543708287317531)) = box216_gram83_run80 := by decide +kernel

private def box216_gram83_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_run80.bind (run (encodedSigns sides) 2 0x43a68195))).map Grid.toRows)
private def box216_gram83_run88 : Option (Grid 12) := box216_gram83_run88Rows.map Grid.ofRows
private theorem box216_gram83_run88_eq : (box216_gram83_run80.bind (run (encodedSigns sides) 2 0x43a68195)) = box216_gram83_run88 := by decide +kernel

private theorem box216_gram83_run : box216_gram79_right.bind (run (encodedSigns sides) 90 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a6739491536381643191839083a953985381538053a14343515031) = box216_gram83_run88 :=
  run_from_eq (encodedSigns sides) 8 82 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a6739491536381643191839083a953985381538053a14343515031 box216_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 74 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a673949153638164319183 box216_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 66 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a6 box216_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 58 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a7316431 box216_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 50 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a471547531 box216_gram83_run32_eq (run_from_eq (encodedSigns sides) 8 42 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a49173805370825041 box216_gram83_run40_eq (run_from_eq (encodedSigns sides) 8 34 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a66431 box216_gram83_run48_eq (run_from_eq (encodedSigns sides) 8 26 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a47154917380537082 box216_gram83_run56_eq (run_from_eq (encodedSigns sides) 8 18 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a793805375437082504187317531643140317310 box216_gram83_run64_eq (run_from_eq (encodedSigns sides) 8 10 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a7938053 box216_gram83_run72_eq (run_from_eq (encodedSigns sides) 8 2 0x43a6819573a463a4715491737543708287317531 box216_gram83_run80_eq (box216_gram83_run88_eq)))))))))))

private def box216_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram83_run88 0 0 1 3 (81126019094305) false).map Grid.toRows)
private def box216_gram83_left : Option (Grid 12) := box216_gram83_leftRows.map Grid.ofRows
private theorem box216_gram83_left_eq : splitChild? (encodedSigns sides) box216_gram83_run88 0 0 1 3 (81126019094305) false = box216_gram83_left := by decide +kernel

private def box216_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram83_run88 0 0 1 3 (81126019094305) true).map Grid.toRows)
private def box216_gram83_right : Option (Grid 12) := box216_gram83_rightRows.map Grid.ofRows
private theorem box216_gram83_right_eq : splitChild? (encodedSigns sides) box216_gram83_run88 0 0 1 3 (81126019094305) true = box216_gram83_right := by decide +kernel

private def box216_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_left.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a04370824351534150418731763164318031403173106310))).map Grid.toRows)
private def box216_gram84_run0 : Option (Grid 12) := box216_gram84_run0Rows.map Grid.ofRows
private theorem box216_gram84_run0_eq : (box216_gram83_left.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a04370824351534150418731763164318031403173106310)) = box216_gram84_run0 := by decide +kernel

private def box216_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram84_run0.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a043708243515341))).map Grid.toRows)
private def box216_gram84_run8 : Option (Grid 12) := box216_gram84_run8Rows.map Grid.ofRows
private theorem box216_gram84_run8_eq : (box216_gram84_run0.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a043708243515341)) = box216_gram84_run8 := by decide +kernel

private def box216_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram84_run8.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a953))).map Grid.toRows)
private def box216_gram84_run16 : Option (Grid 12) := box216_gram84_run16Rows.map Grid.ofRows
private theorem box216_gram84_run16_eq : (box216_gram84_run8.bind (run (encodedSigns sides) 8 0x90a7a9b6a7b670a496a3968390834073a953)) = box216_gram84_run16 := by decide +kernel

private def box216_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram84_run16.bind (run (encodedSigns sides) 1 0x90a7))).map Grid.toRows)
private def box216_gram84_run24 : Option (Grid 12) := box216_gram84_run24Rows.map Grid.ofRows
private theorem box216_gram84_run24_eq : (box216_gram84_run16.bind (run (encodedSigns sides) 1 0x90a7)) = box216_gram84_run24 := by decide +kernel

private theorem box216_gram84_run : box216_gram83_left.bind (run (encodedSigns sides) 25 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a04370824351534150418731763164318031403173106310) = box216_gram84_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a04370824351534150418731763164318031403173106310 box216_gram84_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a043708243515341 box216_gram84_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x90a7a9b6a7b670a496a3968390834073a953 box216_gram84_run16_eq (box216_gram84_run24_eq)))

def box216_gram84 : Tree 12 := .close 25 0x90a7a9b6a7b670a496a3968390834073a95398538053a643a543a04370824351534150418731763164318031403173106310
private theorem box216_gram84_checked : box216_gram84.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram83_left = true :=
  Tree.checkToFrom_close_eq box216_gram84_run (by decide +kernel)

private def box216_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram83_right.bind (run (encodedSigns sides) 5 0x70547541753140317130))).map Grid.toRows)
private def box216_gram85_run0 : Option (Grid 12) := box216_gram85_run0Rows.map Grid.ofRows
private theorem box216_gram85_run0_eq : (box216_gram83_right.bind (run (encodedSigns sides) 5 0x70547541753140317130)) = box216_gram85_run0 := by decide +kernel

private theorem box216_gram85_run : box216_gram83_right.bind (run (encodedSigns sides) 5 0x70547541753140317130) = box216_gram85_run0 :=
  box216_gram85_run0_eq

def box216_gram85 : Tree 12 := .close 5 0x70547541753140317130
private theorem box216_gram85_checked : box216_gram85.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram83_right = true :=
  Tree.checkToFrom_close_eq box216_gram85_run (by decide +kernel)

def box216_gram83 : Tree 12 := .split 90 0x43a6819573a463a47154917375437082873175316431731043a673a463a47154a79380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6643143a6819573a463a491738053708250418731643143a6819573a463a47154753164314031759043a673a463a4a731643143a673a463a4643143a663a4643143a663a4643143a6739491536381643191839083a953985381538053a14343515031 1 3 (81126019094305) box216_gram84 box216_gram85
private theorem box216_gram83_checked : box216_gram83.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram79_right = true :=
  Tree.checkToFrom_split_eq box216_gram83_run box216_gram83_left_eq box216_gram83_right_eq box216_gram84_checked box216_gram85_checked

def box216_gram79 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81744722980277) box216_gram80 box216_gram83
private theorem box216_gram79_checked : box216_gram79.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram78_left = true :=
  Tree.checkToFrom_split_eq box216_gram79_run box216_gram79_left_eq box216_gram79_right_eq box216_gram80_checked box216_gram83_checked

private def box216_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box216_gram86_run0 : Option (Grid 12) := box216_gram86_run0Rows.map Grid.ofRows
private theorem box216_gram86_run0_eq : (box216_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box216_gram86_run0 := by decide +kernel

private def box216_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram86_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box216_gram86_run8 : Option (Grid 12) := box216_gram86_run8Rows.map Grid.ofRows
private theorem box216_gram86_run8_eq : (box216_gram86_run0.bind (run (encodedSigns sides) 1 0x6381)) = box216_gram86_run8 := by decide +kernel

private theorem box216_gram86_run : box216_gram78_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box216_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box216_gram86_run0_eq (box216_gram86_run8_eq)

private def box216_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram86_run8 0 0 3 5 (-81744722980277) false).map Grid.toRows)
private def box216_gram86_left : Option (Grid 12) := box216_gram86_leftRows.map Grid.ofRows
private theorem box216_gram86_left_eq : splitChild? (encodedSigns sides) box216_gram86_run8 0 0 3 5 (-81744722980277) false = box216_gram86_left := by decide +kernel

private def box216_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram86_run8 0 0 3 5 (-81744722980277) true).map Grid.toRows)
private def box216_gram86_right : Option (Grid 12) := box216_gram86_rightRows.map Grid.ofRows
private theorem box216_gram86_right_eq : splitChild? (encodedSigns sides) box216_gram86_run8 0 0 3 5 (-81744722980277) true = box216_gram86_right := by decide +kernel

private def box216_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram86_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450754043a650616451a031403165a8a8939083a95398538053506143516531))).map Grid.toRows)
private def box216_gram87_run0 : Option (Grid 12) := box216_gram87_run0Rows.map Grid.ofRows
private theorem box216_gram87_run0_eq : (box216_gram86_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450754043a650616451a031403165a8a8939083a95398538053506143516531)) = box216_gram87_run0 := by decide +kernel

private def box216_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram87_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450754043a650616451a031403165a8))).map Grid.toRows)
private def box216_gram87_run8 : Option (Grid 12) := box216_gram87_run8Rows.map Grid.ofRows
private theorem box216_gram87_run8_eq : (box216_gram87_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450754043a650616451a031403165a8)) = box216_gram87_run8 := by decide +kernel

private def box216_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram87_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750))).map Grid.toRows)
private def box216_gram87_run16 : Option (Grid 12) := box216_gram87_run16Rows.map Grid.ofRows
private theorem box216_gram87_run16_eq : (box216_gram87_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750)) = box216_gram87_run16 := by decide +kernel

private theorem box216_gram87_run : box216_gram86_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590a7509450754043a650616451a031403165a8a8939083a95398538053506143516531) = box216_gram87_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0x731071547540409773a440317590a7509450754043a650616451a031403165a8a8939083a95398538053506143516531 box216_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 8 0x731071547540409773a440317590a7509450754043a650616451a031403165a8 box216_gram87_run8_eq (box216_gram87_run16_eq))

private def box216_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram87_run16 0 0 1 3 (102419406158709) false).map Grid.toRows)
private def box216_gram87_left : Option (Grid 12) := box216_gram87_leftRows.map Grid.ofRows
private theorem box216_gram87_left_eq : splitChild? (encodedSigns sides) box216_gram87_run16 0 0 1 3 (102419406158709) false = box216_gram87_left := by decide +kernel

private def box216_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram87_run16 0 0 1 3 (102419406158709) true).map Grid.toRows)
private def box216_gram87_right : Option (Grid 12) := box216_gram87_rightRows.map Grid.ofRows
private theorem box216_gram87_right_eq : splitChild? (encodedSigns sides) box216_gram87_run16 0 0 1 3 (102419406158709) true = box216_gram87_right := by decide +kernel

private def box216_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram87_left.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a465838163706250616451435176316531603140316310))).map Grid.toRows)
private def box216_gram88_run0 : Option (Grid 12) := box216_gram88_run0Rows.map Grid.ofRows
private theorem box216_gram88_run0_eq : (box216_gram87_left.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a465838163706250616451435176316531603140316310)) = box216_gram88_run0 := by decide +kernel

private def box216_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run0.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a4658381637062))).map Grid.toRows)
private def box216_gram88_run8 : Option (Grid 12) := box216_gram88_run8Rows.map Grid.ofRows
private theorem box216_gram88_run8_eq : (box216_gram88_run0.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a4658381637062)) = box216_gram88_run8 := by decide +kernel

private def box216_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run8.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a731763140317590))).map Grid.toRows)
private def box216_gram88_run16 : Option (Grid 12) := box216_gram88_run16Rows.map Grid.ofRows
private theorem box216_gram88_run16_eq : (box216_gram88_run8.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a731763140317590)) = box216_gram88_run16 := by decide +kernel

private def box216_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run16.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583))).map Grid.toRows)
private def box216_gram88_run24 : Option (Grid 12) := box216_gram88_run24Rows.map Grid.ofRows
private theorem box216_gram88_run24_eq : (box216_gram88_run16.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583)) = box216_gram88_run24 := by decide +kernel

private def box216_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run24.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590))).map Grid.toRows)
private def box216_gram88_run32 : Option (Grid 12) := box216_gram88_run32Rows.map Grid.ofRows
private theorem box216_gram88_run32_eq : (box216_gram88_run24.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590)) = box216_gram88_run32 := by decide +kernel

private def box216_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run32.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094))).map Grid.toRows)
private def box216_gram88_run40 : Option (Grid 12) := box216_gram88_run40Rows.map Grid.ofRows
private theorem box216_gram88_run40_eq : (box216_gram88_run32.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094)) = box216_gram88_run40 := by decide +kernel

private def box216_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run40.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a9537062))).map Grid.toRows)
private def box216_gram88_run48 : Option (Grid 12) := box216_gram88_run48Rows.map Grid.ofRows
private theorem box216_gram88_run48_eq : (box216_gram88_run40.bind (run (encodedSigns sides) 8 0xa9737310a9b773a5a5747154a793a9537062)) = box216_gram88_run48 := by decide +kernel

private def box216_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram88_run48.bind (run (encodedSigns sides) 1 0xa973))).map Grid.toRows)
private def box216_gram88_run56 : Option (Grid 12) := box216_gram88_run56Rows.map Grid.ofRows
private theorem box216_gram88_run56_eq : (box216_gram88_run48.bind (run (encodedSigns sides) 1 0xa973)) = box216_gram88_run56 := by decide +kernel

private theorem box216_gram88_run : box216_gram87_left.bind (run (encodedSigns sides) 57 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a465838163706250616451435176316531603140316310) = box216_gram88_run56 :=
  run_from_eq (encodedSigns sides) 8 49 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a465838163706250616451435176316531603140316310 box216_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 41 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a4658381637062 box216_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 33 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a731763140317590 box216_gram88_run16_eq (run_from_eq (encodedSigns sides) 8 25 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583 box216_gram88_run24_eq (run_from_eq (encodedSigns sides) 8 17 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590 box216_gram88_run32_eq (run_from_eq (encodedSigns sides) 8 9 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094 box216_gram88_run40_eq (run_from_eq (encodedSigns sides) 8 1 0xa9737310a9b773a5a5747154a793a9537062 box216_gram88_run48_eq (box216_gram88_run56_eq)))))))

def box216_gram88 : Tree 12 := .close 57 0xa9737310a9b773a5a5747154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451a73176314031759094507540731043a673a465838163706250616451435176316531603140316310
private theorem box216_gram88_checked : box216_gram88.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram87_left = true :=
  Tree.checkToFrom_close_eq box216_gram88_run (by decide +kernel)

private def box216_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram87_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310))).map Grid.toRows)
private def box216_gram89_run0 : Option (Grid 12) := box216_gram89_run0Rows.map Grid.ofRows
private theorem box216_gram89_run0_eq : (box216_gram87_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310)) = box216_gram89_run0 := by decide +kernel

private theorem box216_gram89_run : box216_gram87_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310) = box216_gram89_run0 :=
  box216_gram89_run0_eq

def box216_gram89 : Tree 12 := .close 8 0x60212130321032862186638186316310
private theorem box216_gram89_checked : box216_gram89.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram87_right = true :=
  Tree.checkToFrom_close_eq box216_gram89_run (by decide +kernel)

def box216_gram87 : Tree 12 := .split 24 0x731071547540409773a440317590a7509450754043a650616451a031403165a8a8939083a95398538053506143516531 1 3 (102419406158709) box216_gram88 box216_gram89
private theorem box216_gram87_checked : box216_gram87.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram86_left = true :=
  Tree.checkToFrom_split_eq box216_gram87_run box216_gram87_left_eq box216_gram87_right_eq box216_gram88_checked box216_gram89_checked

private def box216_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box216_gram90_run0 : Option (Grid 12) := box216_gram90_run0Rows.map Grid.ofRows
private theorem box216_gram90_run0_eq : (box216_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box216_gram90_run0 := by decide +kernel

private theorem box216_gram90_run : box216_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box216_gram90_run0 :=
  box216_gram90_run0_eq

private def box216_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram90_run0 0 0 1 3 (102419406158709) false).map Grid.toRows)
private def box216_gram90_left : Option (Grid 12) := box216_gram90_leftRows.map Grid.ofRows
private theorem box216_gram90_left_eq : splitChild? (encodedSigns sides) box216_gram90_run0 0 0 1 3 (102419406158709) false = box216_gram90_left := by decide +kernel

private def box216_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram90_run0 0 0 1 3 (102419406158709) true).map Grid.toRows)
private def box216_gram90_right : Option (Grid 12) := box216_gram90_rightRows.map Grid.ofRows
private theorem box216_gram90_right_eq : splitChild? (encodedSigns sides) box216_gram90_run0 0 0 1 3 (102419406158709) true = box216_gram90_right := by decide +kernel

private def box216_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a471437062763164317350754043a673a4645143516531503140316310))).map Grid.toRows)
private def box216_gram91_run0 : Option (Grid 12) := box216_gram91_run0Rows.map Grid.ofRows
private theorem box216_gram91_run0_eq : (box216_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a471437062763164317350754043a673a4645143516531503140316310)) = box216_gram91_run0 := by decide +kernel

private def box216_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4714370627631643173507540))).map Grid.toRows)
private def box216_gram91_run8 : Option (Grid 12) := box216_gram91_run8Rows.map Grid.ofRows
private theorem box216_gram91_run8_eq : (box216_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4714370627631643173507540)) = box216_gram91_run8 := by decide +kernel

private def box216_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram91_run8.bind (run (encodedSigns sides) 3 0x734171307310))).map Grid.toRows)
private def box216_gram91_run16 : Option (Grid 12) := box216_gram91_run16Rows.map Grid.ofRows
private theorem box216_gram91_run16_eq : (box216_gram91_run8.bind (run (encodedSigns sides) 3 0x734171307310)) = box216_gram91_run16 := by decide +kernel

private theorem box216_gram91_run : box216_gram90_left.bind (run (encodedSigns sides) 19 0x73417130731043a673a471437062763164317350754043a673a4645143516531503140316310) = box216_gram91_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x73417130731043a673a471437062763164317350754043a673a4645143516531503140316310 box216_gram91_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x73417130731043a673a4714370627631643173507540 box216_gram91_run8_eq (box216_gram91_run16_eq))

def box216_gram91 : Tree 12 := .close 19 0x73417130731043a673a471437062763164317350754043a673a4645143516531503140316310
private theorem box216_gram91_checked : box216_gram91.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram90_left = true :=
  Tree.checkToFrom_close_eq box216_gram91_run (by decide +kernel)

private def box216_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram90_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310))).map Grid.toRows)
private def box216_gram92_run0 : Option (Grid 12) := box216_gram92_run0Rows.map Grid.ofRows
private theorem box216_gram92_run0_eq : (box216_gram90_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310)) = box216_gram92_run0 := by decide +kernel

private theorem box216_gram92_run : box216_gram90_right.bind (run (encodedSigns sides) 8 0x60212130321032862186638186316310) = box216_gram92_run0 :=
  box216_gram92_run0_eq

def box216_gram92 : Tree 12 := .close 8 0x60212130321032862186638186316310
private theorem box216_gram92_checked : box216_gram92.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram90_right = true :=
  Tree.checkToFrom_close_eq box216_gram92_run (by decide +kernel)

def box216_gram90 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102419406158709) box216_gram91 box216_gram92
private theorem box216_gram90_checked : box216_gram90.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram86_right = true :=
  Tree.checkToFrom_split_eq box216_gram90_run box216_gram90_left_eq box216_gram90_right_eq box216_gram91_checked box216_gram92_checked

def box216_gram86 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81744722980277) box216_gram87 box216_gram90
private theorem box216_gram86_checked : box216_gram86.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram78_right = true :=
  Tree.checkToFrom_split_eq box216_gram86_run box216_gram86_left_eq box216_gram86_right_eq box216_gram87_checked box216_gram90_checked

def box216_gram78 : Tree 12 := .split 1 0x9853 1 3 (91772712626507) box216_gram79 box216_gram86
theorem box216_gram78_checked : box216_gram78.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram68_right = true :=
  Tree.checkToFrom_split_eq box216_gram78_run box216_gram78_left_eq box216_gram78_right_eq box216_gram79_checked box216_gram86_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

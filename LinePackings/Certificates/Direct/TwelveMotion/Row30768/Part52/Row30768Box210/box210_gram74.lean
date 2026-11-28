module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

/-! # Motion replay on coherence interval 210
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box210_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram66_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box210_gram74_run0 : Option (Grid 12) := box210_gram74_run0Rows.map Grid.ofRows
private theorem box210_gram74_run0_eq : (box210_gram66_right.bind (run (encodedSigns sides) 1 0x9853)) = box210_gram74_run0 := by decide +kernel

private theorem box210_gram74_run : box210_gram66_right.bind (run (encodedSigns sides) 1 0x9853) = box210_gram74_run0 :=
  box210_gram74_run0_eq

private def box210_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram74_run0 0 0 1 3 (91649457411137) false).map Grid.toRows)
private def box210_gram74_left : Option (Grid 12) := box210_gram74_leftRows.map Grid.ofRows
private theorem box210_gram74_left_eq : splitChild? (encodedSigns sides) box210_gram74_run0 0 0 1 3 (91649457411137) false = box210_gram74_left := by decide +kernel

private def box210_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram74_run0 0 0 1 3 (91649457411137) true).map Grid.toRows)
private def box210_gram74_right : Option (Grid 12) := box210_gram74_rightRows.map Grid.ofRows
private theorem box210_gram74_right_eq : splitChild? (encodedSigns sides) box210_gram74_run0 0 0 1 3 (91649457411137) true = box210_gram74_right := by decide +kernel

private def box210_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram74_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a66310a98560838053638163108095815343515031))).map Grid.toRows)
private def box210_gram75_run0 : Option (Grid 12) := box210_gram75_run0Rows.map Grid.ofRows
private theorem box210_gram75_run0_eq : (box210_gram74_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a66310a98560838053638163108095815343515031)) = box210_gram75_run0 := by decide +kernel

private def box210_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram75_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a66310a985))).map Grid.toRows)
private def box210_gram75_run8 : Option (Grid 12) := box210_gram75_run8Rows.map Grid.ofRows
private theorem box210_gram75_run8_eq : (box210_gram75_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a66310a985)) = box210_gram75_run8 := by decide +kernel

private def box210_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram75_run8.bind (run (encodedSigns sides) 3 0x43a6643143a6))).map Grid.toRows)
private def box210_gram75_run16 : Option (Grid 12) := box210_gram75_run16Rows.map Grid.ofRows
private theorem box210_gram75_run16_eq : (box210_gram75_run8.bind (run (encodedSigns sides) 3 0x43a6643143a6)) = box210_gram75_run16 := by decide +kernel

private theorem box210_gram75_run : box210_gram74_left.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a6643143a6643143a66310a98560838053638163108095815343515031) = box210_gram75_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x43a6643143a6643143a6643143a6643143a66310a98560838053638163108095815343515031 box210_gram75_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x43a6643143a6643143a6643143a6643143a66310a985 box210_gram75_run8_eq (box210_gram75_run16_eq))

private def box210_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram75_run16 0 0 3 5 (-81688193351845) false).map Grid.toRows)
private def box210_gram75_left : Option (Grid 12) := box210_gram75_leftRows.map Grid.ofRows
private theorem box210_gram75_left_eq : splitChild? (encodedSigns sides) box210_gram75_run16 0 0 3 5 (-81688193351845) false = box210_gram75_left := by decide +kernel

private def box210_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram75_run16 0 0 3 5 (-81688193351845) true).map Grid.toRows)
private def box210_gram75_right : Option (Grid 12) := box210_gram75_rightRows.map Grid.ofRows
private theorem box210_gram75_right_eq : splitChild? (encodedSigns sides) box210_gram75_run16 0 0 3 5 (-81688193351845) true = box210_gram75_right := by decide +kernel

private def box210_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram75_left.bind (run (encodedSigns sides) 4 0xa7509853a0535031))).map Grid.toRows)
private def box210_gram76_run0 : Option (Grid 12) := box210_gram76_run0Rows.map Grid.ofRows
private theorem box210_gram76_run0_eq : (box210_gram75_left.bind (run (encodedSigns sides) 4 0xa7509853a0535031)) = box210_gram76_run0 := by decide +kernel

private theorem box210_gram76_run : box210_gram75_left.bind (run (encodedSigns sides) 4 0xa7509853a0535031) = box210_gram76_run0 :=
  box210_gram76_run0_eq

private def box210_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram76_run0 0 0 1 3 (80956423301889) false).map Grid.toRows)
private def box210_gram76_left : Option (Grid 12) := box210_gram76_leftRows.map Grid.ofRows
private theorem box210_gram76_left_eq : splitChild? (encodedSigns sides) box210_gram76_run0 0 0 1 3 (80956423301889) false = box210_gram76_left := by decide +kernel

private def box210_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram76_run0 0 0 1 3 (80956423301889) true).map Grid.toRows)
private def box210_gram76_right : Option (Grid 12) := box210_gram76_rightRows.map Grid.ofRows
private theorem box210_gram76_right_eq : splitChild? (encodedSigns sides) box210_gram76_run0 0 0 1 3 (80956423301889) true = box210_gram76_right := by decide +kernel

private def box210_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram76_left.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a473949083815380534351643150316310))).map Grid.toRows)
private def box210_gram77_run0 : Option (Grid 12) := box210_gram77_run0Rows.map Grid.ofRows
private theorem box210_gram77_run0_eq : (box210_gram76_left.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a473949083815380534351643150316310)) = box210_gram77_run0 := by decide +kernel

private def box210_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram77_run0.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a4))).map Grid.toRows)
private def box210_gram77_run8 : Option (Grid 12) := box210_gram77_run8Rows.map Grid.ofRows
private theorem box210_gram77_run8_eq : (box210_gram77_run0.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a4)) = box210_gram77_run8 := by decide +kernel

private def box210_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram77_run8.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a4715470828731))).map Grid.toRows)
private def box210_gram77_run16 : Option (Grid 12) := box210_gram77_run16Rows.map Grid.ofRows
private theorem box210_gram77_run16_eq : (box210_gram77_run8.bind (run (encodedSigns sides) 8 0x7431437031707130731073a4715470828731753140317540731043a673a4715470828731)) = box210_gram77_run16 := by decide +kernel

private def box210_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram77_run16.bind (run (encodedSigns sides) 8 0x7431437031707130731073a47154708287317531))).map Grid.toRows)
private def box210_gram77_run24 : Option (Grid 12) := box210_gram77_run24Rows.map Grid.ofRows
private theorem box210_gram77_run24_eq : (box210_gram77_run16.bind (run (encodedSigns sides) 8 0x7431437031707130731073a47154708287317531)) = box210_gram77_run24 := by decide +kernel

private def box210_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram77_run24.bind (run (encodedSigns sides) 2 0x74314370))).map Grid.toRows)
private def box210_gram77_run32 : Option (Grid 12) := box210_gram77_run32Rows.map Grid.ofRows
private theorem box210_gram77_run32_eq : (box210_gram77_run24.bind (run (encodedSigns sides) 2 0x74314370)) = box210_gram77_run32 := by decide +kernel

private theorem box210_gram77_run : box210_gram76_left.bind (run (encodedSigns sides) 34 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a473949083815380534351643150316310) = box210_gram77_run32 :=
  run_from_eq (encodedSigns sides) 8 26 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a473949083815380534351643150316310 box210_gram77_run0_eq (run_from_eq (encodedSigns sides) 8 18 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a4 box210_gram77_run8_eq (run_from_eq (encodedSigns sides) 8 10 0x7431437031707130731073a4715470828731753140317540731043a673a4715470828731 box210_gram77_run16_eq (run_from_eq (encodedSigns sides) 8 2 0x7431437031707130731073a47154708287317531 box210_gram77_run24_eq (box210_gram77_run32_eq))))

def box210_gram77 : Tree 12 := .close 34 0x7431437031707130731073a4715470828731753140317540731043a673a47154708287317531643140317590a75043a673a463a473949083815380534351643150316310
private theorem box210_gram77_checked : box210_gram77.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram76_left = true :=
  Tree.checkToFrom_close_eq box210_gram77_run (by decide +kernel)

private def box210_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram76_right.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310))).map Grid.toRows)
private def box210_gram78_run0 : Option (Grid 12) := box210_gram78_run0Rows.map Grid.ofRows
private theorem box210_gram78_run0_eq : (box210_gram76_right.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310)) = box210_gram78_run0 := by decide +kernel

private def box210_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram78_run0.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a49083))).map Grid.toRows)
private def box210_gram78_run8 : Option (Grid 12) := box210_gram78_run8Rows.map Grid.ofRows
private theorem box210_gram78_run8_eq : (box210_gram78_run0.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a49083)) = box210_gram78_run8 := by decide +kernel

private def box210_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram78_run8.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381))).map Grid.toRows)
private def box210_gram78_run16 : Option (Grid 12) := box210_gram78_run16Rows.map Grid.ofRows
private theorem box210_gram78_run16_eq : (box210_gram78_run8.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381)) = box210_gram78_run16 := by decide +kernel

private def box210_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram78_run16.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590))).map Grid.toRows)
private def box210_gram78_run24 : Option (Grid 12) := box210_gram78_run24Rows.map Grid.ofRows
private theorem box210_gram78_run24_eq : (box210_gram78_run16.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590)) = box210_gram78_run24 := by decide +kernel

private def box210_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram78_run24.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a6))).map Grid.toRows)
private def box210_gram78_run32 : Option (Grid 12) := box210_gram78_run32Rows.map Grid.ofRows
private theorem box210_gram78_run32_eq : (box210_gram78_run24.bind (run (encodedSigns sides) 8 0x74a3a793a953731073a4a5747154708287317590a7407540731043a6)) = box210_gram78_run32 := by decide +kernel

private def box210_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram78_run32.bind (run (encodedSigns sides) 6 0x74a3a793a953731073a4a574))).map Grid.toRows)
private def box210_gram78_run40 : Option (Grid 12) := box210_gram78_run40Rows.map Grid.ofRows
private theorem box210_gram78_run40_eq : (box210_gram78_run32.bind (run (encodedSigns sides) 6 0x74a3a793a953731073a4a574)) = box210_gram78_run40 := by decide +kernel

private theorem box210_gram78_run : box210_gram76_right.bind (run (encodedSigns sides) 46 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310) = box210_gram78_run40 :=
  run_from_eq (encodedSigns sides) 8 38 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310 box210_gram78_run0_eq (run_from_eq (encodedSigns sides) 8 30 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a49083 box210_gram78_run8_eq (run_from_eq (encodedSigns sides) 8 22 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381 box210_gram78_run16_eq (run_from_eq (encodedSigns sides) 8 14 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590 box210_gram78_run24_eq (run_from_eq (encodedSigns sides) 8 6 0x74a3a793a953731073a4a5747154708287317590a7407540731043a6 box210_gram78_run32_eq (box210_gram78_run40_eq)))))

def box210_gram78 : Tree 12 := .close 46 0x74a3a793a953731073a4a5747154708287317590a7407540731043a673a47154a04370828731643140317590a7507540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310
private theorem box210_gram78_checked : box210_gram78.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram76_right = true :=
  Tree.checkToFrom_close_eq box210_gram78_run (by decide +kernel)

def box210_gram76 : Tree 12 := .split 4 0xa7509853a0535031 1 3 (80956423301889) box210_gram77 box210_gram78
private theorem box210_gram76_checked : box210_gram76.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram75_left = true :=
  Tree.checkToFrom_split_eq box210_gram76_run box210_gram76_left_eq box210_gram76_right_eq box210_gram77_checked box210_gram78_checked

private def box210_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram75_right.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a794739491839083a9539853a053805343515031))).map Grid.toRows)
private def box210_gram79_run0 : Option (Grid 12) := box210_gram79_run0Rows.map Grid.ofRows
private theorem box210_gram79_run0_eq : (box210_gram75_right.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a794739491839083a9539853a053805343515031)) = box210_gram79_run0 := by decide +kernel

private def box210_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run0.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a7947394))).map Grid.toRows)
private def box210_gram79_run8 : Option (Grid 12) := box210_gram79_run8Rows.map Grid.ofRows
private theorem box210_gram79_run8_eq : (box210_gram79_run0.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a7947394)) = box210_gram79_run8 := by decide +kernel

private def box210_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run8.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153))).map Grid.toRows)
private def box210_gram79_run16 : Option (Grid 12) := box210_gram79_run16Rows.map Grid.ofRows
private theorem box210_gram79_run16_eq : (box210_gram79_run8.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153)) = box210_gram79_run16 := by decide +kernel

private def box210_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run16.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431))).map Grid.toRows)
private def box210_gram79_run24 : Option (Grid 12) := box210_gram79_run24Rows.map Grid.ofRows
private theorem box210_gram79_run24_eq : (box210_gram79_run16.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431)) = box210_gram79_run24 := by decide +kernel

private def box210_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run24.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a4))).map Grid.toRows)
private def box210_gram79_run32 : Option (Grid 12) := box210_gram79_run32Rows.map Grid.ofRows
private theorem box210_gram79_run32_eq : (box210_gram79_run24.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a4)) = box210_gram79_run32 := by decide +kernel

private def box210_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run32.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731))).map Grid.toRows)
private def box210_gram79_run40 : Option (Grid 12) := box210_gram79_run40Rows.map Grid.ofRows
private theorem box210_gram79_run40_eq : (box210_gram79_run32.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731)) = box210_gram79_run40 := by decide +kernel

private def box210_gram79_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run40.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a68195))).map Grid.toRows)
private def box210_gram79_run48 : Option (Grid 12) := box210_gram79_run48Rows.map Grid.ofRows
private theorem box210_gram79_run48_eq : (box210_gram79_run40.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a68195)) = box210_gram79_run48 := by decide +kernel

private def box210_gram79_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run48.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491734073805375437082))).map Grid.toRows)
private def box210_gram79_run56 : Option (Grid 12) := box210_gram79_run56Rows.map Grid.ofRows
private theorem box210_gram79_run56_eq : (box210_gram79_run48.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491734073805375437082)) = box210_gram79_run56 := by decide +kernel

private def box210_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run56.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195))).map Grid.toRows)
private def box210_gram79_run64 : Option (Grid 12) := box210_gram79_run64Rows.map Grid.ofRows
private theorem box210_gram79_run64_eq : (box210_gram79_run56.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195)) = box210_gram79_run64 := by decide +kernel

private def box210_gram79_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run64.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082))).map Grid.toRows)
private def box210_gram79_run72 : Option (Grid 12) := box210_gram79_run72Rows.map Grid.ofRows
private theorem box210_gram79_run72_eq : (box210_gram79_run64.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082)) = box210_gram79_run72 := by decide +kernel

private def box210_gram79_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run72.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6))).map Grid.toRows)
private def box210_gram79_run80 : Option (Grid 12) := box210_gram79_run80Rows.map Grid.ofRows
private theorem box210_gram79_run80_eq : (box210_gram79_run72.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6)) = box210_gram79_run80 := by decide +kernel

private def box210_gram79_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run80.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543))).map Grid.toRows)
private def box210_gram79_run88 : Option (Grid 12) := box210_gram79_run88Rows.map Grid.ofRows
private theorem box210_gram79_run88_eq : (box210_gram79_run80.bind (run (encodedSigns sides) 8 0x71a3a1437143435131707130731043a673a471547543)) = box210_gram79_run88 := by decide +kernel

private def box210_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram79_run88.bind (run (encodedSigns sides) 3 0x71a3a1437143))).map Grid.toRows)
private def box210_gram79_run96 : Option (Grid 12) := box210_gram79_run96Rows.map Grid.ofRows
private theorem box210_gram79_run96_eq : (box210_gram79_run88.bind (run (encodedSigns sides) 3 0x71a3a1437143)) = box210_gram79_run96 := by decide +kernel

private theorem box210_gram79_run : box210_gram75_right.bind (run (encodedSigns sides) 99 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a794739491839083a9539853a053805343515031) = box210_gram79_run96 :=
  run_from_eq (encodedSigns sides) 8 91 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a794739491839083a9539853a053805343515031 box210_gram79_run0_eq (run_from_eq (encodedSigns sides) 8 83 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a7947394 box210_gram79_run8_eq (run_from_eq (encodedSigns sides) 8 75 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153 box210_gram79_run16_eq (run_from_eq (encodedSigns sides) 8 67 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431 box210_gram79_run24_eq (run_from_eq (encodedSigns sides) 8 59 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a4 box210_gram79_run32_eq (run_from_eq (encodedSigns sides) 8 51 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731 box210_gram79_run40_eq (run_from_eq (encodedSigns sides) 8 43 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a68195 box210_gram79_run48_eq (run_from_eq (encodedSigns sides) 8 35 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491734073805375437082 box210_gram79_run56_eq (run_from_eq (encodedSigns sides) 8 27 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195 box210_gram79_run64_eq (run_from_eq (encodedSigns sides) 8 19 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082 box210_gram79_run72_eq (run_from_eq (encodedSigns sides) 8 11 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6 box210_gram79_run80_eq (run_from_eq (encodedSigns sides) 8 3 0x71a3a1437143435131707130731043a673a471547543 box210_gram79_run88_eq (box210_gram79_run96_eq))))))))))))

def box210_gram79 : Tree 12 := .close 99 0x71a3a1437143435131707130731043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4715491738053708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173915375316431a790759073a463a4a794739491839083a9539853a053805343515031
private theorem box210_gram79_checked : box210_gram79.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram75_right = true :=
  Tree.checkToFrom_close_eq box210_gram79_run (by decide +kernel)

def box210_gram75 : Tree 12 := .split 19 0x43a6643143a6643143a6643143a6643143a66310a98560838053638163108095815343515031 3 5 (-81688193351845) box210_gram76 box210_gram79
private theorem box210_gram75_checked : box210_gram75.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram74_left = true :=
  Tree.checkToFrom_split_eq box210_gram75_run box210_gram75_left_eq box210_gram75_right_eq box210_gram76_checked box210_gram79_checked

private def box210_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram74_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a9856381602121307310))).map Grid.toRows)
private def box210_gram80_run0 : Option (Grid 12) := box210_gram80_run0Rows.map Grid.ofRows
private theorem box210_gram80_run0_eq : (box210_gram74_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a9856381602121307310)) = box210_gram80_run0 := by decide +kernel

private def box210_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram80_run0.bind (run (encodedSigns sides) 3 0x638181636531))).map Grid.toRows)
private def box210_gram80_run8 : Option (Grid 12) := box210_gram80_run8Rows.map Grid.ofRows
private theorem box210_gram80_run8_eq : (box210_gram80_run0.bind (run (encodedSigns sides) 3 0x638181636531)) = box210_gram80_run8 := by decide +kernel

private theorem box210_gram80_run : box210_gram74_right.bind (run (encodedSigns sides) 11 0x638181636531603163108095a9856381602121307310) = box210_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x638181636531603163108095a9856381602121307310 box210_gram80_run0_eq (box210_gram80_run8_eq)

private def box210_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram80_run8 0 0 3 5 (-81688193351845) false).map Grid.toRows)
private def box210_gram80_left : Option (Grid 12) := box210_gram80_leftRows.map Grid.ofRows
private theorem box210_gram80_left_eq : splitChild? (encodedSigns sides) box210_gram80_run8 0 0 3 5 (-81688193351845) false = box210_gram80_left := by decide +kernel

private def box210_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram80_run8 0 0 3 5 (-81688193351845) true).map Grid.toRows)
private def box210_gram80_right : Option (Grid 12) := box210_gram80_rightRows.map Grid.ofRows
private theorem box210_gram80_right_eq : splitChild? (encodedSigns sides) box210_gram80_run8 0 0 3 5 (-81688193351845) true = box210_gram80_right := by decide +kernel

private def box210_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram80_left.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a89390832163a95398538053328150616531))).map Grid.toRows)
private def box210_gram81_run0 : Option (Grid 12) := box210_gram81_run0Rows.map Grid.ofRows
private theorem box210_gram81_run0_eq : (box210_gram80_left.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a89390832163a95398538053328150616531)) = box210_gram81_run0 := by decide +kernel

private def box210_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_run0.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a893))).map Grid.toRows)
private def box210_gram81_run8 : Option (Grid 12) := box210_gram81_run8Rows.map Grid.ofRows
private theorem box210_gram81_run8_eq : (box210_gram81_run0.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a893)) = box210_gram81_run8 := by decide +kernel

private def box210_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_run8.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a6))).map Grid.toRows)
private def box210_gram81_run16 : Option (Grid 12) := box210_gram81_run16Rows.map Grid.ofRows
private theorem box210_gram81_run16_eq : (box210_gram81_run8.bind (run (encodedSigns sides) 8 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a6)) = box210_gram81_run16 := by decide +kernel

private def box210_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_run16.bind (run (encodedSigns sides) 8 0x73107154a7932163328194507540409721633281945032104097))).map Grid.toRows)
private def box210_gram81_run24 : Option (Grid 12) := box210_gram81_run24Rows.map Grid.ofRows
private theorem box210_gram81_run24_eq : (box210_gram81_run16.bind (run (encodedSigns sides) 8 0x73107154a7932163328194507540409721633281945032104097)) = box210_gram81_run24 := by decide +kernel

private def box210_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_run24.bind (run (encodedSigns sides) 5 0x73107154a79321633281))).map Grid.toRows)
private def box210_gram81_run32 : Option (Grid 12) := box210_gram81_run32Rows.map Grid.ofRows
private theorem box210_gram81_run32_eq : (box210_gram81_run24.bind (run (encodedSigns sides) 5 0x73107154a79321633281)) = box210_gram81_run32 := by decide +kernel

private theorem box210_gram81_run : box210_gram80_left.bind (run (encodedSigns sides) 37 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a89390832163a95398538053328150616531) = box210_gram81_run32 :=
  run_from_eq (encodedSigns sides) 8 29 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a89390832163a95398538053328150616531 box210_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 21 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a893 box210_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 13 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a6 box210_gram81_run16_eq (run_from_eq (encodedSigns sides) 8 5 0x73107154a7932163328194507540409721633281945032104097 box210_gram81_run24_eq (box210_gram81_run32_eq))))

private def box210_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram81_run32 0 0 1 3 (102342491520385) false).map Grid.toRows)
private def box210_gram81_left : Option (Grid 12) := box210_gram81_leftRows.map Grid.ofRows
private theorem box210_gram81_left_eq : splitChild? (encodedSigns sides) box210_gram81_run32 0 0 1 3 (102342491520385) false = box210_gram81_left := by decide +kernel

private def box210_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram81_run32 0 0 1 3 (102342491520385) true).map Grid.toRows)
private def box210_gram81_right : Option (Grid 12) := box210_gram81_rightRows.map Grid.ofRows
private theorem box210_gram81_right_eq : splitChild? (encodedSigns sides) box210_gram81_run32 0 0 1 3 (102342491520385) true = box210_gram81_right := by decide +kernel

private def box210_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_left.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a465838163706250616451435186317631653140316310))).map Grid.toRows)
private def box210_gram82_run0 : Option (Grid 12) := box210_gram82_run0Rows.map Grid.ofRows
private theorem box210_gram82_run0_eq : (box210_gram81_left.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a465838163706250616451435186317631653140316310)) = box210_gram82_run0 := by decide +kernel

private def box210_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram82_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a4658381637062))).map Grid.toRows)
private def box210_gram82_run8 : Option (Grid 12) := box210_gram82_run8Rows.map Grid.ofRows
private theorem box210_gram82_run8_eq : (box210_gram82_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a4658381637062)) = box210_gram82_run8 := by decide +kernel

private def box210_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram82_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a79370626381506176314031759094507540))).map Grid.toRows)
private def box210_gram82_run16 : Option (Grid 12) := box210_gram82_run16Rows.map Grid.ofRows
private theorem box210_gram82_run16_eq : (box210_gram82_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a79370626381506176314031759094507540)) = box210_gram82_run16 := by decide +kernel

private def box210_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram82_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793))).map Grid.toRows)
private def box210_gram82_run24 : Option (Grid 12) := box210_gram82_run24Rows.map Grid.ofRows
private theorem box210_gram82_run24_eq : (box210_gram82_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793)) = box210_gram82_run24 := by decide +kernel

private def box210_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram82_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a953706276317590))).map Grid.toRows)
private def box210_gram82_run32 : Option (Grid 12) := box210_gram82_run32Rows.map Grid.ofRows
private theorem box210_gram82_run32_eq : (box210_gram82_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a953706276317590)) = box210_gram82_run32 := by decide +kernel

private def box210_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram82_run32.bind (run (encodedSigns sides) 7 0xa154a593a973a953975375407310))).map Grid.toRows)
private def box210_gram82_run40 : Option (Grid 12) := box210_gram82_run40Rows.map Grid.ofRows
private theorem box210_gram82_run40_eq : (box210_gram82_run32.bind (run (encodedSigns sides) 7 0xa154a593a973a953975375407310)) = box210_gram82_run40 := by decide +kernel

private theorem box210_gram82_run : box210_gram81_left.bind (run (encodedSigns sides) 47 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a465838163706250616451435186317631653140316310) = box210_gram82_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a465838163706250616451435186317631653140316310 box210_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 31 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a4658381637062 box210_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 23 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a79370626381506176314031759094507540 box210_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 15 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793 box210_gram82_run24_eq (run_from_eq (encodedSigns sides) 8 7 0xa154a593a973a95397537540731073a5a5747154a793a953706276317590 box210_gram82_run32_eq (box210_gram82_run40_eq)))))

def box210_gram82 : Tree 12 := .close 47 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a47094a5747154a793706263815061763140317590945075407310409743a6a18673a465838163706250616451435186317631653140316310
private theorem box210_gram82_checked : box210_gram82.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram81_left = true :=
  Tree.checkToFrom_close_eq box210_gram82_run (by decide +kernel)

private def box210_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram81_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310))).map Grid.toRows)
private def box210_gram83_run0 : Option (Grid 12) := box210_gram83_run0Rows.map Grid.ofRows
private theorem box210_gram83_run0_eq : (box210_gram81_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310)) = box210_gram83_run0 := by decide +kernel

private def box210_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram83_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381))).map Grid.toRows)
private def box210_gram83_run8 : Option (Grid 12) := box210_gram83_run8Rows.map Grid.ofRows
private theorem box210_gram83_run8_eq : (box210_gram83_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381)) = box210_gram83_run8 := by decide +kernel

private def box210_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram83_run8.bind (run (encodedSigns sides) 3 0x432121303210))).map Grid.toRows)
private def box210_gram83_run16 : Option (Grid 12) := box210_gram83_run16Rows.map Grid.ofRows
private theorem box210_gram83_run16_eq : (box210_gram83_run8.bind (run (encodedSigns sides) 3 0x432121303210)) = box210_gram83_run16 := by decide +kernel

private theorem box210_gram83_run : box210_gram81_right.bind (run (encodedSigns sides) 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310) = box210_gram83_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x4321213032104297328621869485928384638163638132813261645143518631653121306310 box210_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x43212130321042973286218694859283846381636381 box210_gram83_run8_eq (box210_gram83_run16_eq))

def box210_gram83 : Tree 12 := .close 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310
private theorem box210_gram83_checked : box210_gram83.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram81_right = true :=
  Tree.checkToFrom_close_eq box210_gram83_run (by decide +kernel)

def box210_gram81 : Tree 12 := .split 37 0x73107154a793216332819450754040972163328194503210409773a42163a731403175909450735043a63281506164514031321065a843a6a89390832163a95398538053328150616531 1 3 (102342491520385) box210_gram82 box210_gram83
private theorem box210_gram81_checked : box210_gram81.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram80_left = true :=
  Tree.checkToFrom_split_eq box210_gram81_run box210_gram81_left_eq box210_gram81_right_eq box210_gram82_checked box210_gram83_checked

private def box210_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram80_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351))).map Grid.toRows)
private def box210_gram84_run0 : Option (Grid 12) := box210_gram84_run0Rows.map Grid.ofRows
private theorem box210_gram84_run0_eq : (box210_gram80_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351)) = box210_gram84_run0 := by decide +kernel

private def box210_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram84_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6))).map Grid.toRows)
private def box210_gram84_run8 : Option (Grid 12) := box210_gram84_run8Rows.map Grid.ofRows
private theorem box210_gram84_run8_eq : (box210_gram84_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6)) = box210_gram84_run8 := by decide +kernel

private def box210_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram84_run8.bind (run (encodedSigns sides) 1 0xa793))).map Grid.toRows)
private def box210_gram84_run16 : Option (Grid 12) := box210_gram84_run16Rows.map Grid.ofRows
private theorem box210_gram84_run16_eq : (box210_gram84_run8.bind (run (encodedSigns sides) 1 0xa793)) = box210_gram84_run16 := by decide +kernel

private theorem box210_gram84_run : box210_gram80_right.bind (run (encodedSigns sides) 17 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351) = box210_gram84_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351 box210_gram84_run0_eq (run_from_eq (encodedSigns sides) 8 1 0xa79373107154754073a432814031759043a6 box210_gram84_run8_eq (box210_gram84_run16_eq))

private def box210_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram84_run16 0 0 1 3 (102342491520385) false).map Grid.toRows)
private def box210_gram84_left : Option (Grid 12) := box210_gram84_leftRows.map Grid.ofRows
private theorem box210_gram84_left_eq : splitChild? (encodedSigns sides) box210_gram84_run16 0 0 1 3 (102342491520385) false = box210_gram84_left := by decide +kernel

private def box210_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram84_run16 0 0 1 3 (102342491520385) true).map Grid.toRows)
private def box210_gram84_right : Option (Grid 12) := box210_gram84_rightRows.map Grid.ofRows
private theorem box210_gram84_right_eq : splitChild? (encodedSigns sides) box210_gram84_run16 0 0 1 3 (102342491520385) true = box210_gram84_right := by decide +kernel

private def box210_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram84_left.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310))).map Grid.toRows)
private def box210_gram85_run0 : Option (Grid 12) := box210_gram85_run0Rows.map Grid.ofRows
private theorem box210_gram85_run0_eq : (box210_gram84_left.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310)) = box210_gram85_run0 := by decide +kernel

private def box210_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram85_run0.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062))).map Grid.toRows)
private def box210_gram85_run8 : Option (Grid 12) := box210_gram85_run8Rows.map Grid.ofRows
private theorem box210_gram85_run8_eq : (box210_gram85_run0.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062)) = box210_gram85_run8 := by decide +kernel

private def box210_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram85_run8.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6))).map Grid.toRows)
private def box210_gram85_run16 : Option (Grid 12) := box210_gram85_run16Rows.map Grid.ofRows
private theorem box210_gram85_run16_eq : (box210_gram85_run8.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6)) = box210_gram85_run16 := by decide +kernel

private def box210_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram85_run16.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082))).map Grid.toRows)
private def box210_gram85_run24 : Option (Grid 12) := box210_gram85_run24Rows.map Grid.ofRows
private theorem box210_gram85_run24_eq : (box210_gram85_run16.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082)) = box210_gram85_run24 := by decide +kernel

private def box210_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram85_run24.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a4))).map Grid.toRows)
private def box210_gram85_run32 : Option (Grid 12) := box210_gram85_run32Rows.map Grid.ofRows
private theorem box210_gram85_run32_eq : (box210_gram85_run24.bind (run (encodedSigns sides) 8 0x6321327031702170713021307310321073a4)) = box210_gram85_run32 := by decide +kernel

private def box210_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram85_run32.bind (run (encodedSigns sides) 1 0x6321))).map Grid.toRows)
private def box210_gram85_run40 : Option (Grid 12) := box210_gram85_run40Rows.map Grid.ofRows
private theorem box210_gram85_run40_eq : (box210_gram85_run32.bind (run (encodedSigns sides) 1 0x6321)) = box210_gram85_run40 := by decide +kernel

private theorem box210_gram85_run : box210_gram84_left.bind (run (encodedSigns sides) 41 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310) = box210_gram85_run40 :=
  run_from_eq (encodedSigns sides) 8 33 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310 box210_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 25 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062 box210_gram85_run8_eq (run_from_eq (encodedSigns sides) 8 17 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6 box210_gram85_run16_eq (run_from_eq (encodedSigns sides) 8 9 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082 box210_gram85_run24_eq (run_from_eq (encodedSigns sides) 8 1 0x6321327031702170713021307310321073a4 box210_gram85_run32_eq (box210_gram85_run40_eq)))))

def box210_gram85 : Tree 12 := .close 41 0x6321327031702170713021307310321073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310
private theorem box210_gram85_checked : box210_gram85.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram84_left = true :=
  Tree.checkToFrom_close_eq box210_gram85_run (by decide +kernel)

private def box210_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram84_right.bind (run (encodedSigns sides) 8 0x328132612130328621868163638186316310))).map Grid.toRows)
private def box210_gram86_run0 : Option (Grid 12) := box210_gram86_run0Rows.map Grid.ofRows
private theorem box210_gram86_run0_eq : (box210_gram84_right.bind (run (encodedSigns sides) 8 0x328132612130328621868163638186316310)) = box210_gram86_run0 := by decide +kernel

private def box210_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram86_run0.bind (run (encodedSigns sides) 1 0x3281))).map Grid.toRows)
private def box210_gram86_run8 : Option (Grid 12) := box210_gram86_run8Rows.map Grid.ofRows
private theorem box210_gram86_run8_eq : (box210_gram86_run0.bind (run (encodedSigns sides) 1 0x3281)) = box210_gram86_run8 := by decide +kernel

private theorem box210_gram86_run : box210_gram84_right.bind (run (encodedSigns sides) 9 0x328132612130328621868163638186316310) = box210_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x328132612130328621868163638186316310 box210_gram86_run0_eq (box210_gram86_run8_eq)

def box210_gram86 : Tree 12 := .close 9 0x328132612130328621868163638186316310
private theorem box210_gram86_checked : box210_gram86.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram84_right = true :=
  Tree.checkToFrom_close_eq box210_gram86_run (by decide +kernel)

def box210_gram84 : Tree 12 := .split 17 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351 1 3 (102342491520385) box210_gram85 box210_gram86
private theorem box210_gram84_checked : box210_gram84.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram80_right = true :=
  Tree.checkToFrom_split_eq box210_gram84_run box210_gram84_left_eq box210_gram84_right_eq box210_gram85_checked box210_gram86_checked

def box210_gram80 : Tree 12 := .split 11 0x638181636531603163108095a9856381602121307310 3 5 (-81688193351845) box210_gram81 box210_gram84
private theorem box210_gram80_checked : box210_gram80.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram74_right = true :=
  Tree.checkToFrom_split_eq box210_gram80_run box210_gram80_left_eq box210_gram80_right_eq box210_gram81_checked box210_gram84_checked

def box210_gram74 : Tree 12 := .split 1 0x9853 1 3 (91649457411137) box210_gram75 box210_gram80
theorem box210_gram74_checked : box210_gram74.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram66_right = true :=
  Tree.checkToFrom_split_eq box210_gram74_run box210_gram74_left_eq box210_gram74_right_eq box210_gram75_checked box210_gram80_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

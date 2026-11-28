module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

/-! # Motion replay on coherence interval 218
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box218_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram68_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box218_gram78_run0 : Option (Grid 12) := box218_gram78_run0Rows.map Grid.ofRows
private theorem box218_gram78_run0_eq : (box218_gram68_right.bind (run (encodedSigns sides) 1 0x9853)) = box218_gram78_run0 := by decide +kernel

private theorem box218_gram78_run : box218_gram68_right.bind (run (encodedSigns sides) 1 0x9853) = box218_gram78_run0 :=
  box218_gram78_run0_eq

private def box218_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram78_run0 0 0 1 3 (91813677523585) false).map Grid.toRows)
private def box218_gram78_left : Option (Grid 12) := box218_gram78_leftRows.map Grid.ofRows
private theorem box218_gram78_left_eq : splitChild? (encodedSigns sides) box218_gram78_run0 0 0 1 3 (91813677523585) false = box218_gram78_left := by decide +kernel

private def box218_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram78_run0 0 0 1 3 (91813677523585) true).map Grid.toRows)
private def box218_gram78_right : Option (Grid 12) := box218_gram78_rightRows.map Grid.ofRows
private theorem box218_gram78_right_eq : splitChild? (encodedSigns sides) box218_gram78_run0 0 0 1 3 (91813677523585) true = box218_gram78_right := by decide +kernel

private def box218_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box218_gram79_run0 : Option (Grid 12) := box218_gram79_run0Rows.map Grid.ofRows
private theorem box218_gram79_run0_eq : (box218_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box218_gram79_run0 := by decide +kernel

private theorem box218_gram79_run : box218_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box218_gram79_run0 :=
  box218_gram79_run0_eq

private def box218_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram79_run0 0 0 3 5 (-81763459692069) false).map Grid.toRows)
private def box218_gram79_left : Option (Grid 12) := box218_gram79_leftRows.map Grid.ofRows
private theorem box218_gram79_left_eq : splitChild? (encodedSigns sides) box218_gram79_run0 0 0 3 5 (-81763459692069) false = box218_gram79_left := by decide +kernel

private def box218_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram79_run0 0 0 3 5 (-81763459692069) true).map Grid.toRows)
private def box218_gram79_right : Option (Grid 12) := box218_gram79_rightRows.map Grid.ofRows
private theorem box218_gram79_right_eq : splitChild? (encodedSigns sides) box218_gram79_run0 0 0 3 5 (-81763459692069) true = box218_gram79_right := by decide +kernel

private def box218_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a750918398538153a0535031))).map Grid.toRows)
private def box218_gram80_run0 : Option (Grid 12) := box218_gram80_run0Rows.map Grid.ofRows
private theorem box218_gram80_run0_eq : (box218_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a750918398538153a0535031)) = box218_gram80_run0 := by decide +kernel

private def box218_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram80_run0.bind (run (encodedSigns sides) 4 0x43a6643143a66431))).map Grid.toRows)
private def box218_gram80_run8 : Option (Grid 12) := box218_gram80_run8Rows.map Grid.ofRows
private theorem box218_gram80_run8_eq : (box218_gram80_run0.bind (run (encodedSigns sides) 4 0x43a6643143a66431)) = box218_gram80_run8 := by decide +kernel

private theorem box218_gram80_run : box218_gram79_left.bind (run (encodedSigns sides) 12 0x43a6643143a6643143a66381a750918398538153a0535031) = box218_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 4 0x43a6643143a6643143a66381a750918398538153a0535031 box218_gram80_run0_eq (box218_gram80_run8_eq)

private def box218_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram80_run8 0 0 1 3 (81182460525551) false).map Grid.toRows)
private def box218_gram80_left : Option (Grid 12) := box218_gram80_leftRows.map Grid.ofRows
private theorem box218_gram80_left_eq : splitChild? (encodedSigns sides) box218_gram80_run8 0 0 1 3 (81182460525551) false = box218_gram80_left := by decide +kernel

private def box218_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram80_run8 0 0 1 3 (81182460525551) true).map Grid.toRows)
private def box218_gram80_right : Option (Grid 12) := box218_gram80_rightRows.map Grid.ofRows
private theorem box218_gram80_right_eq : splitChild? (encodedSigns sides) box218_gram80_run8 0 0 1 3 (81182460525551) true = box218_gram80_right := by decide +kernel

private def box218_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box218_gram81_run0 : Option (Grid 12) := box218_gram81_run0Rows.map Grid.ofRows
private theorem box218_gram81_run0_eq : (box218_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310)) = box218_gram81_run0 := by decide +kernel

private def box218_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a4))).map Grid.toRows)
private def box218_gram81_run8 : Option (Grid 12) := box218_gram81_run8Rows.map Grid.ofRows
private theorem box218_gram81_run8_eq : (box218_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a4)) = box218_gram81_run8 := by decide +kernel

private def box218_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531))).map Grid.toRows)
private def box218_gram81_run16 : Option (Grid 12) := box218_gram81_run16Rows.map Grid.ofRows
private theorem box218_gram81_run16_eq : (box218_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531)) = box218_gram81_run16 := by decide +kernel

private def box218_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540))).map Grid.toRows)
private def box218_gram81_run24 : Option (Grid 12) := box218_gram81_run24Rows.map Grid.ofRows
private theorem box218_gram81_run24_eq : (box218_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540)) = box218_gram81_run24 := by decide +kernel

private def box218_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram81_run24.bind (run (encodedSigns sides) 3 0x734171307310))).map Grid.toRows)
private def box218_gram81_run32 : Option (Grid 12) := box218_gram81_run32Rows.map Grid.ofRows
private theorem box218_gram81_run32_eq : (box218_gram81_run24.bind (run (encodedSigns sides) 3 0x734171307310)) = box218_gram81_run32 := by decide +kernel

private theorem box218_gram81_run : box218_gram80_left.bind (run (encodedSigns sides) 35 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310) = box218_gram81_run32 :=
  run_from_eq (encodedSigns sides) 8 27 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310 box218_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 19 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a4 box218_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 11 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531 box218_gram81_run16_eq (run_from_eq (encodedSigns sides) 8 3 0x73417130731043a673a4715470828731753164317540 box218_gram81_run24_eq (box218_gram81_run32_eq))))

def box218_gram81 : Tree 12 := .close 35 0x73417130731043a673a4715470828731753164317540731043a673a463a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310
private theorem box218_gram81_checked : box218_gram81.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram80_left = true :=
  Tree.checkToFrom_close_eq box218_gram81_run (by decide +kernel)

private def box218_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram80_right.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box218_gram82_run0 : Option (Grid 12) := box218_gram82_run0Rows.map Grid.ofRows
private theorem box218_gram82_run0_eq : (box218_gram80_right.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box218_gram82_run0 := by decide +kernel

private def box218_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run0.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053))).map Grid.toRows)
private def box218_gram82_run8 : Option (Grid 12) := box218_gram82_run8Rows.map Grid.ofRows
private theorem box218_gram82_run8_eq : (box218_gram82_run0.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053)) = box218_gram82_run8 := by decide +kernel

private def box218_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run8.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a4715470828731))).map Grid.toRows)
private def box218_gram82_run16 : Option (Grid 12) := box218_gram82_run16Rows.map Grid.ofRows
private theorem box218_gram82_run16_eq : (box218_gram82_run8.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a4715470828731)) = box218_gram82_run16 := by decide +kernel

private def box218_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run16.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a1437082873164314031))).map Grid.toRows)
private def box218_gram82_run24 : Option (Grid 12) := box218_gram82_run24Rows.map Grid.ofRows
private theorem box218_gram82_run24_eq : (box218_gram82_run16.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a1437082873164314031)) = box218_gram82_run24 := by decide +kernel

private def box218_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run24.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a7318731403175407310))).map Grid.toRows)
private def box218_gram82_run32 : Option (Grid 12) := box218_gram82_run32Rows.map Grid.ofRows
private theorem box218_gram82_run32_eq : (box218_gram82_run24.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a7318731403175407310)) = box218_gram82_run32 := by decide +kernel

private def box218_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run32.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574))).map Grid.toRows)
private def box218_gram82_run40 : Option (Grid 12) := box218_gram82_run40Rows.map Grid.ofRows
private theorem box218_gram82_run40_eq : (box218_gram82_run32.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574)) = box218_gram82_run40 := by decide +kernel

private def box218_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run40.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793))).map Grid.toRows)
private def box218_gram82_run48 : Option (Grid 12) := box218_gram82_run48Rows.map Grid.ofRows
private theorem box218_gram82_run48_eq : (box218_gram82_run40.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793)) = box218_gram82_run48 := by decide +kernel

private def box218_gram82_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram82_run48.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793))).map Grid.toRows)
private def box218_gram82_run56 : Option (Grid 12) := box218_gram82_run56Rows.map Grid.ofRows
private theorem box218_gram82_run56_eq : (box218_gram82_run48.bind (run (encodedSigns sides) 8 0x731073bab3a9a9b7715497a375a3a793)) = box218_gram82_run56 := by decide +kernel

private theorem box218_gram82_run : box218_gram80_right.bind (run (encodedSigns sides) 64 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310) = box218_gram82_run56 :=
  run_from_eq (encodedSigns sides) 8 56 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310 box218_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 48 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053 box218_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 40 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a4715470828731 box218_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 32 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a1437082873164314031 box218_gram82_run24_eq (run_from_eq (encodedSigns sides) 8 24 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a7318731403175407310 box218_gram82_run32_eq (run_from_eq (encodedSigns sides) 8 16 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574 box218_gram82_run40_eq (run_from_eq (encodedSigns sides) 8 8 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793 box218_gram82_run48_eq (box218_gram82_run56_eq)))))))

def box218_gram82 : Tree 12 := .close 64 0x731073bab3a9a9b7715497a375a3a793a953708275907310a5747154a7938793a9537082759097507540731073a4a574715487937082a731873140317540731043a673a47154a143708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box218_gram82_checked : box218_gram82.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram80_right = true :=
  Tree.checkToFrom_close_eq box218_gram82_run (by decide +kernel)

def box218_gram80 : Tree 12 := .split 12 0x43a6643143a6643143a66381a750918398538153a0535031 1 3 (81182460525551) box218_gram81 box218_gram82
private theorem box218_gram80_checked : box218_gram80.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram79_left = true :=
  Tree.checkToFrom_split_eq box218_gram80_run box218_gram80_left_eq box218_gram80_right_eq box218_gram81_checked box218_gram82_checked

private def box218_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram79_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a6915363816431739491839083a95398538153805343515031))).map Grid.toRows)
private def box218_gram83_run0 : Option (Grid 12) := box218_gram83_run0Rows.map Grid.ofRows
private theorem box218_gram83_run0_eq : (box218_gram79_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a6915363816431739491839083a95398538153805343515031)) = box218_gram83_run0 := by decide +kernel

private def box218_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a69153638164317394))).map Grid.toRows)
private def box218_gram83_run8 : Option (Grid 12) := box218_gram83_run8Rows.map Grid.ofRows
private theorem box218_gram83_run8_eq : (box218_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a69153638164317394)) = box218_gram83_run8 := by decide +kernel

private def box218_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4))).map Grid.toRows)
private def box218_gram83_run16 : Option (Grid 12) := box218_gram83_run16Rows.map Grid.ofRows
private theorem box218_gram83_run16_eq : (box218_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4)) = box218_gram83_run16 := by decide +kernel

private def box218_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a6))).map Grid.toRows)
private def box218_gram83_run24 : Option (Grid 12) := box218_gram83_run24Rows.map Grid.ofRows
private theorem box218_gram83_run24_eq : (box218_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a6)) = box218_gram83_run24 := by decide +kernel

private def box218_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6))).map Grid.toRows)
private def box218_gram83_run32 : Option (Grid 12) := box218_gram83_run32Rows.map Grid.ofRows
private theorem box218_gram83_run32_eq : (box218_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6)) = box218_gram83_run32 := by decide +kernel

private def box218_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4))).map Grid.toRows)
private def box218_gram83_run40 : Option (Grid 12) := box218_gram83_run40Rows.map Grid.ofRows
private theorem box218_gram83_run40_eq : (box218_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a4715491736431731043a673a463a4)) = box218_gram83_run40 := by decide +kernel

private def box218_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_run40.bind (run (encodedSigns sides) 3 0x43a6819573a4))).map Grid.toRows)
private def box218_gram83_run48 : Option (Grid 12) := box218_gram83_run48Rows.map Grid.ofRows
private theorem box218_gram83_run48_eq : (box218_gram83_run40.bind (run (encodedSigns sides) 3 0x43a6819573a4)) = box218_gram83_run48 := by decide +kernel

private theorem box218_gram83_run : box218_gram79_right.bind (run (encodedSigns sides) 51 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a6915363816431739491839083a95398538153805343515031) = box218_gram83_run48 :=
  run_from_eq (encodedSigns sides) 8 43 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a6915363816431739491839083a95398538153805343515031 box218_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 35 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a69153638164317394 box218_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 27 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4 box218_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 19 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a6 box218_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 11 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6 box218_gram83_run32_eq (run_from_eq (encodedSigns sides) 8 3 0x43a6819573a463a4715491736431731043a673a463a4 box218_gram83_run40_eq (box218_gram83_run48_eq))))))

private def box218_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram83_run48 0 0 1 3 (81182460525551) false).map Grid.toRows)
private def box218_gram83_left : Option (Grid 12) := box218_gram83_leftRows.map Grid.ofRows
private theorem box218_gram83_left_eq : splitChild? (encodedSigns sides) box218_gram83_run48 0 0 1 3 (81182460525551) false = box218_gram83_left := by decide +kernel

private def box218_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram83_run48 0 0 1 3 (81182460525551) true).map Grid.toRows)
private def box218_gram83_right : Option (Grid 12) := box218_gram83_rightRows.map Grid.ofRows
private theorem box218_gram83_right_eq : splitChild? (encodedSigns sides) box218_gram83_run48 0 0 1 3 (81182460525551) true = box218_gram83_right := by decide +kernel

private def box218_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_left.bind (run (encodedSigns sides) 8 0x704140313170713043a673a471547082435187317531643180316310))).map Grid.toRows)
private def box218_gram84_run0 : Option (Grid 12) := box218_gram84_run0Rows.map Grid.ofRows
private theorem box218_gram84_run0_eq : (box218_gram83_left.bind (run (encodedSigns sides) 8 0x704140313170713043a673a471547082435187317531643180316310)) = box218_gram84_run0 := by decide +kernel

private def box218_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram84_run0.bind (run (encodedSigns sides) 6 0x704140313170713043a673a4))).map Grid.toRows)
private def box218_gram84_run8 : Option (Grid 12) := box218_gram84_run8Rows.map Grid.ofRows
private theorem box218_gram84_run8_eq : (box218_gram84_run0.bind (run (encodedSigns sides) 6 0x704140313170713043a673a4)) = box218_gram84_run8 := by decide +kernel

private theorem box218_gram84_run : box218_gram83_left.bind (run (encodedSigns sides) 14 0x704140313170713043a673a471547082435187317531643180316310) = box218_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 6 0x704140313170713043a673a471547082435187317531643180316310 box218_gram84_run0_eq (box218_gram84_run8_eq)

def box218_gram84 : Tree 12 := .close 14 0x704140313170713043a673a471547082435187317531643180316310
private theorem box218_gram84_checked : box218_gram84.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram83_left = true :=
  Tree.checkToFrom_close_eq box218_gram84_run (by decide +kernel)

private def box218_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram83_right.bind (run (encodedSigns sides) 8 0x704170314031713043a673a4715475437082435187317531643173106310))).map Grid.toRows)
private def box218_gram85_run0 : Option (Grid 12) := box218_gram85_run0Rows.map Grid.ofRows
private theorem box218_gram85_run0_eq : (box218_gram83_right.bind (run (encodedSigns sides) 8 0x704170314031713043a673a4715475437082435187317531643173106310)) = box218_gram85_run0 := by decide +kernel

private def box218_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram85_run0.bind (run (encodedSigns sides) 7 0x704170314031713043a673a47154))).map Grid.toRows)
private def box218_gram85_run8 : Option (Grid 12) := box218_gram85_run8Rows.map Grid.ofRows
private theorem box218_gram85_run8_eq : (box218_gram85_run0.bind (run (encodedSigns sides) 7 0x704170314031713043a673a47154)) = box218_gram85_run8 := by decide +kernel

private theorem box218_gram85_run : box218_gram83_right.bind (run (encodedSigns sides) 15 0x704170314031713043a673a4715475437082435187317531643173106310) = box218_gram85_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x704170314031713043a673a4715475437082435187317531643173106310 box218_gram85_run0_eq (box218_gram85_run8_eq)

def box218_gram85 : Tree 12 := .close 15 0x704170314031713043a673a4715475437082435187317531643173106310
private theorem box218_gram85_checked : box218_gram85.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram83_right = true :=
  Tree.checkToFrom_close_eq box218_gram85_run (by decide +kernel)

def box218_gram83 : Tree 12 := .split 51 0x43a6819573a463a4715491736431731043a673a463a4805370825041873175316431403143a6819573a463a4715475316431759043a673a463a471547531643143a673a463a4a7936431731043a6915363816431739491839083a95398538153805343515031 1 3 (81182460525551) box218_gram84 box218_gram85
private theorem box218_gram83_checked : box218_gram83.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram79_right = true :=
  Tree.checkToFrom_split_eq box218_gram83_run box218_gram83_left_eq box218_gram83_right_eq box218_gram84_checked box218_gram85_checked

def box218_gram79 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81763459692069) box218_gram80 box218_gram83
private theorem box218_gram79_checked : box218_gram79.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram78_left = true :=
  Tree.checkToFrom_split_eq box218_gram79_run box218_gram79_left_eq box218_gram79_right_eq box218_gram80_checked box218_gram83_checked

private def box218_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box218_gram86_run0 : Option (Grid 12) := box218_gram86_run0Rows.map Grid.ofRows
private theorem box218_gram86_run0_eq : (box218_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box218_gram86_run0 := by decide +kernel

private def box218_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram86_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box218_gram86_run8 : Option (Grid 12) := box218_gram86_run8Rows.map Grid.ofRows
private theorem box218_gram86_run8_eq : (box218_gram86_run0.bind (run (encodedSigns sides) 1 0x6381)) = box218_gram86_run8 := by decide +kernel

private theorem box218_gram86_run : box218_gram78_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box218_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box218_gram86_run0_eq (box218_gram86_run8_eq)

private def box218_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram86_run8 0 0 3 5 (-81763459692069) false).map Grid.toRows)
private def box218_gram86_left : Option (Grid 12) := box218_gram86_leftRows.map Grid.ofRows
private theorem box218_gram86_left_eq : splitChild? (encodedSigns sides) box218_gram86_run8 0 0 3 5 (-81763459692069) false = box218_gram86_left := by decide +kernel

private def box218_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram86_run8 0 0 3 5 (-81763459692069) true).map Grid.toRows)
private def box218_gram86_right : Option (Grid 12) := box218_gram86_rightRows.map Grid.ofRows
private theorem box218_gram86_right_eq : splitChild? (encodedSigns sides) box218_gram86_run8 0 0 3 5 (-81763459692069) true = box218_gram86_right := by decide +kernel

private def box218_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram86_left.bind (run (encodedSigns sides) 8 0x731073a471547590a750754043a650616451a031403165a843a6a8939083a95398538053506164516531))).map Grid.toRows)
private def box218_gram87_run0 : Option (Grid 12) := box218_gram87_run0Rows.map Grid.ofRows
private theorem box218_gram87_run0_eq : (box218_gram86_left.bind (run (encodedSigns sides) 8 0x731073a471547590a750754043a650616451a031403165a843a6a8939083a95398538053506164516531)) = box218_gram87_run0 := by decide +kernel

private def box218_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram87_run0.bind (run (encodedSigns sides) 8 0x731073a471547590a750754043a650616451a031403165a843a6))).map Grid.toRows)
private def box218_gram87_run8 : Option (Grid 12) := box218_gram87_run8Rows.map Grid.ofRows
private theorem box218_gram87_run8_eq : (box218_gram87_run0.bind (run (encodedSigns sides) 8 0x731073a471547590a750754043a650616451a031403165a843a6)) = box218_gram87_run8 := by decide +kernel

private def box218_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram87_run8.bind (run (encodedSigns sides) 5 0x731073a471547590a750))).map Grid.toRows)
private def box218_gram87_run16 : Option (Grid 12) := box218_gram87_run16Rows.map Grid.ofRows
private theorem box218_gram87_run16_eq : (box218_gram87_run8.bind (run (encodedSigns sides) 5 0x731073a471547590a750)) = box218_gram87_run16 := by decide +kernel

private theorem box218_gram87_run : box218_gram86_left.bind (run (encodedSigns sides) 21 0x731073a471547590a750754043a650616451a031403165a843a6a8939083a95398538053506164516531) = box218_gram87_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0x731073a471547590a750754043a650616451a031403165a843a6a8939083a95398538053506164516531 box218_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 5 0x731073a471547590a750754043a650616451a031403165a843a6 box218_gram87_run8_eq (box218_gram87_run16_eq))

private def box218_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram87_run16 0 0 1 3 (102444894521619) false).map Grid.toRows)
private def box218_gram87_left : Option (Grid 12) := box218_gram87_leftRows.map Grid.ofRows
private theorem box218_gram87_left_eq : splitChild? (encodedSigns sides) box218_gram87_run16 0 0 1 3 (102444894521619) false = box218_gram87_left := by decide +kernel

private def box218_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram87_run16 0 0 1 3 (102444894521619) true).map Grid.toRows)
private def box218_gram87_right : Option (Grid 12) := box218_gram87_rightRows.map Grid.ofRows
private theorem box218_gram87_right_eq : splitChild? (encodedSigns sides) box218_gram87_run16 0 0 1 3 (102444894521619) true = box218_gram87_right := by decide +kernel

private def box218_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram87_left.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a46583816376437062506164514351863176316531603140316310))).map Grid.toRows)
private def box218_gram88_run0 : Option (Grid 12) := box218_gram88_run0Rows.map Grid.ofRows
private theorem box218_gram88_run0_eq : (box218_gram87_left.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a46583816376437062506164514351863176316531603140316310)) = box218_gram88_run0 := by decide +kernel

private def box218_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a465838163764370625061))).map Grid.toRows)
private def box218_gram88_run8 : Option (Grid 12) := box218_gram88_run8Rows.map Grid.ofRows
private theorem box218_gram88_run8_eq : (box218_gram88_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a465838163764370625061)) = box218_gram88_run8 := by decide +kernel

private def box218_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a47154706263815061645176314031759094507540))).map Grid.toRows)
private def box218_gram88_run16 : Option (Grid 12) := box218_gram88_run16Rows.map Grid.ofRows
private theorem box218_gram88_run16_eq : (box218_gram88_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a47154706263815061645176314031759094507540)) = box218_gram88_run16 := by decide +kernel

private def box218_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062))).map Grid.toRows)
private def box218_gram88_run24 : Option (Grid 12) := box218_gram88_run24Rows.map Grid.ofRows
private theorem box218_gram88_run24_eq : (box218_gram88_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062)) = box218_gram88_run24 := by decide +kernel

private def box218_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590))).map Grid.toRows)
private def box218_gram88_run32 : Option (Grid 12) := box218_gram88_run32Rows.map Grid.ofRows
private theorem box218_gram88_run32_eq : (box218_gram88_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590)) = box218_gram88_run32 := by decide +kernel

private def box218_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a953706276317590754073104097))).map Grid.toRows)
private def box218_gram88_run40 : Option (Grid 12) := box218_gram88_run40Rows.map Grid.ofRows
private theorem box218_gram88_run40_eq : (box218_gram88_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a953706276317590754073104097)) = box218_gram88_run40 := by decide +kernel

private def box218_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154))).map Grid.toRows)
private def box218_gram88_run48 : Option (Grid 12) := box218_gram88_run48Rows.map Grid.ofRows
private theorem box218_gram88_run48_eq : (box218_gram88_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154)) = box218_gram88_run48 := by decide +kernel

private def box218_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram88_run48.bind (run (encodedSigns sides) 1 0xa154))).map Grid.toRows)
private def box218_gram88_run56 : Option (Grid 12) := box218_gram88_run56Rows.map Grid.ofRows
private theorem box218_gram88_run56_eq : (box218_gram88_run48.bind (run (encodedSigns sides) 1 0xa154)) = box218_gram88_run56 := by decide +kernel

private theorem box218_gram88_run : box218_gram87_left.bind (run (encodedSigns sides) 57 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a46583816376437062506164514351863176316531603140316310) = box218_gram88_run56 :=
  run_from_eq (encodedSigns sides) 8 49 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a46583816376437062506164514351863176316531603140316310 box218_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 41 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a465838163764370625061 box218_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 33 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a47154706263815061645176314031759094507540 box218_gram88_run16_eq (run_from_eq (encodedSigns sides) 8 25 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062 box218_gram88_run24_eq (run_from_eq (encodedSigns sides) 8 17 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590 box218_gram88_run32_eq (run_from_eq (encodedSigns sides) 8 9 0xa154a593a973a9539753731073a5a5747154a793a953706276317590754073104097 box218_gram88_run40_eq (run_from_eq (encodedSigns sides) 8 1 0xa154a593a973a9539753731073a5a5747154 box218_gram88_run48_eq (box218_gram88_run56_eq)))))))

def box218_gram88 : Tree 12 := .close 57 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381506164517631403175909450754043a6a18673a46583816376437062506164514351863176316531603140316310
private theorem box218_gram88_checked : box218_gram88.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram87_left = true :=
  Tree.checkToFrom_close_eq box218_gram88_run (by decide +kernel)

private def box218_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box218_gram89_run0 : Option (Grid 12) := box218_gram89_run0Rows.map Grid.ofRows
private theorem box218_gram89_run0_eq : (box218_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box218_gram89_run0 := by decide +kernel

private theorem box218_gram89_run : box218_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box218_gram89_run0 :=
  box218_gram89_run0_eq

def box218_gram89 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box218_gram89_checked : box218_gram89.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram87_right = true :=
  Tree.checkToFrom_close_eq box218_gram89_run (by decide +kernel)

def box218_gram87 : Tree 12 := .split 21 0x731073a471547590a750754043a650616451a031403165a843a6a8939083a95398538053506164516531 1 3 (102444894521619) box218_gram88 box218_gram89
private theorem box218_gram87_checked : box218_gram87.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram86_left = true :=
  Tree.checkToFrom_split_eq box218_gram87_run box218_gram87_left_eq box218_gram87_right_eq box218_gram88_checked box218_gram89_checked

private def box218_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box218_gram90_run0 : Option (Grid 12) := box218_gram90_run0Rows.map Grid.ofRows
private theorem box218_gram90_run0_eq : (box218_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box218_gram90_run0 := by decide +kernel

private theorem box218_gram90_run : box218_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box218_gram90_run0 :=
  box218_gram90_run0_eq

private def box218_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram90_run0 0 0 1 3 (102444894521619) false).map Grid.toRows)
private def box218_gram90_left : Option (Grid 12) := box218_gram90_leftRows.map Grid.ofRows
private theorem box218_gram90_left_eq : splitChild? (encodedSigns sides) box218_gram90_run0 0 0 1 3 (102444894521619) false = box218_gram90_left := by decide +kernel

private def box218_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram90_run0 0 0 1 3 (102444894521619) true).map Grid.toRows)
private def box218_gram90_right : Option (Grid 12) := box218_gram90_rightRows.map Grid.ofRows
private theorem box218_gram90_right_eq : splitChild? (encodedSigns sides) box218_gram90_run0 0 0 1 3 (102444894521619) true = box218_gram90_right := by decide +kernel

private def box218_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a750735043a673a4a16381538053a043645143516531503140316310))).map Grid.toRows)
private def box218_gram91_run0 : Option (Grid 12) := box218_gram91_run0Rows.map Grid.ofRows
private theorem box218_gram91_run0_eq : (box218_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a750735043a673a4a16381538053a043645143516531503140316310)) = box218_gram91_run0 := by decide +kernel

private def box218_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a750735043a673a4a1638153))).map Grid.toRows)
private def box218_gram91_run8 : Option (Grid 12) := box218_gram91_run8Rows.map Grid.ofRows
private theorem box218_gram91_run8_eq : (box218_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a750735043a673a4a1638153)) = box218_gram91_run8 := by decide +kernel

private def box218_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram91_run8.bind (run (encodedSigns sides) 5 0x73417130731073a471a4))).map Grid.toRows)
private def box218_gram91_run16 : Option (Grid 12) := box218_gram91_run16Rows.map Grid.ofRows
private theorem box218_gram91_run16_eq : (box218_gram91_run8.bind (run (encodedSigns sides) 5 0x73417130731073a471a4)) = box218_gram91_run16 := by decide +kernel

private theorem box218_gram91_run : box218_gram90_left.bind (run (encodedSigns sides) 21 0x73417130731073a471a470828731a750735043a673a4a16381538053a043645143516531503140316310) = box218_gram91_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0x73417130731073a471a470828731a750735043a673a4a16381538053a043645143516531503140316310 box218_gram91_run0_eq (run_from_eq (encodedSigns sides) 8 5 0x73417130731073a471a470828731a750735043a673a4a1638153 box218_gram91_run8_eq (box218_gram91_run16_eq))

def box218_gram91 : Tree 12 := .close 21 0x73417130731073a471a470828731a750735043a673a4a16381538053a043645143516531503140316310
private theorem box218_gram91_checked : box218_gram91.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram90_left = true :=
  Tree.checkToFrom_close_eq box218_gram91_run (by decide +kernel)

private def box218_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box218_gram92_run0 : Option (Grid 12) := box218_gram92_run0Rows.map Grid.ofRows
private theorem box218_gram92_run0_eq : (box218_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box218_gram92_run0 := by decide +kernel

private theorem box218_gram92_run : box218_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box218_gram92_run0 :=
  box218_gram92_run0_eq

def box218_gram92 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box218_gram92_checked : box218_gram92.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram90_right = true :=
  Tree.checkToFrom_close_eq box218_gram92_run (by decide +kernel)

def box218_gram90 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102444894521619) box218_gram91 box218_gram92
private theorem box218_gram90_checked : box218_gram90.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram86_right = true :=
  Tree.checkToFrom_split_eq box218_gram90_run box218_gram90_left_eq box218_gram90_right_eq box218_gram91_checked box218_gram92_checked

def box218_gram86 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81763459692069) box218_gram87 box218_gram90
private theorem box218_gram86_checked : box218_gram86.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram78_right = true :=
  Tree.checkToFrom_split_eq box218_gram86_run box218_gram86_left_eq box218_gram86_right_eq box218_gram87_checked box218_gram90_checked

def box218_gram78 : Tree 12 := .split 1 0x9853 1 3 (91813677523585) box218_gram79 box218_gram86
theorem box218_gram78_checked : box218_gram78.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram68_right = true :=
  Tree.checkToFrom_split_eq box218_gram78_run box218_gram78_left_eq box218_gram78_right_eq box218_gram79_checked box218_gram86_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

/-! # Motion replay on coherence interval 217
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box217_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram68_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box217_gram78_run0 : Option (Grid 12) := box217_gram78_run0Rows.map Grid.ofRows
private theorem box217_gram78_run0_eq : (box217_gram68_right.bind (run (encodedSigns sides) 1 0x9853)) = box217_gram78_run0 := by decide +kernel

private theorem box217_gram78_run : box217_gram68_right.bind (run (encodedSigns sides) 1 0x9853) = box217_gram78_run0 :=
  box217_gram78_run0_eq

private def box217_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram78_run0 0 0 1 3 (91793202617340) false).map Grid.toRows)
private def box217_gram78_left : Option (Grid 12) := box217_gram78_leftRows.map Grid.ofRows
private theorem box217_gram78_left_eq : splitChild? (encodedSigns sides) box217_gram78_run0 0 0 1 3 (91793202617340) false = box217_gram78_left := by decide +kernel

private def box217_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram78_run0 0 0 1 3 (91793202617340) true).map Grid.toRows)
private def box217_gram78_right : Option (Grid 12) := box217_gram78_rightRows.map Grid.ofRows
private theorem box217_gram78_right_eq : splitChild? (encodedSigns sides) box217_gram78_run0 0 0 1 3 (91793202617340) true = box217_gram78_right := by decide +kernel

private def box217_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box217_gram79_run0 : Option (Grid 12) := box217_gram79_run0Rows.map Grid.ofRows
private theorem box217_gram79_run0_eq : (box217_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box217_gram79_run0 := by decide +kernel

private theorem box217_gram79_run : box217_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box217_gram79_run0 :=
  box217_gram79_run0_eq

private def box217_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram79_run0 0 0 3 5 (-81754098004814) false).map Grid.toRows)
private def box217_gram79_left : Option (Grid 12) := box217_gram79_leftRows.map Grid.ofRows
private theorem box217_gram79_left_eq : splitChild? (encodedSigns sides) box217_gram79_run0 0 0 3 5 (-81754098004814) false = box217_gram79_left := by decide +kernel

private def box217_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram79_run0 0 0 3 5 (-81754098004814) true).map Grid.toRows)
private def box217_gram79_right : Option (Grid 12) := box217_gram79_rightRows.map Grid.ofRows
private theorem box217_gram79_right_eq : splitChild? (encodedSigns sides) box217_gram79_run0 0 0 3 5 (-81754098004814) true = box217_gram79_right := by decide +kernel

private def box217_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a66381a750918398538153a0535031))).map Grid.toRows)
private def box217_gram80_run0 : Option (Grid 12) := box217_gram80_run0Rows.map Grid.ofRows
private theorem box217_gram80_run0_eq : (box217_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a66381a750918398538153a0535031)) = box217_gram80_run0 := by decide +kernel

private def box217_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram80_run0.bind (run (encodedSigns sides) 2 0x43a66431))).map Grid.toRows)
private def box217_gram80_run8 : Option (Grid 12) := box217_gram80_run8Rows.map Grid.ofRows
private theorem box217_gram80_run8_eq : (box217_gram80_run0.bind (run (encodedSigns sides) 2 0x43a66431)) = box217_gram80_run8 := by decide +kernel

private theorem box217_gram80_run : box217_gram79_left.bind (run (encodedSigns sides) 10 0x43a6643143a66381a750918398538153a0535031) = box217_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0x43a6643143a66381a750918398538153a0535031 box217_gram80_run0_eq (box217_gram80_run8_eq)

private def box217_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram80_run8 0 0 1 3 (81154245492295) false).map Grid.toRows)
private def box217_gram80_left : Option (Grid 12) := box217_gram80_leftRows.map Grid.ofRows
private theorem box217_gram80_left_eq : splitChild? (encodedSigns sides) box217_gram80_run8 0 0 1 3 (81154245492295) false = box217_gram80_left := by decide +kernel

private def box217_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram80_run8 0 0 1 3 (81154245492295) true).map Grid.toRows)
private def box217_gram80_right : Option (Grid 12) := box217_gram80_rightRows.map Grid.ofRows
private theorem box217_gram80_right_eq : splitChild? (encodedSigns sides) box217_gram80_run8 0 0 1 3 (81154245492295) true = box217_gram80_right := by decide +kernel

private def box217_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box217_gram81_run0 : Option (Grid 12) := box217_gram81_run0Rows.map Grid.ofRows
private theorem box217_gram81_run0_eq : (box217_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310)) = box217_gram81_run0 := by decide +kernel

private def box217_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a4))).map Grid.toRows)
private def box217_gram81_run8 : Option (Grid 12) := box217_gram81_run8Rows.map Grid.ofRows
private theorem box217_gram81_run8_eq : (box217_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a4)) = box217_gram81_run8 := by decide +kernel

private def box217_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531))).map Grid.toRows)
private def box217_gram81_run16 : Option (Grid 12) := box217_gram81_run16Rows.map Grid.ofRows
private theorem box217_gram81_run16_eq : (box217_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731073a471547082873175317540731043a673a47154708287317531)) = box217_gram81_run16 := by decide +kernel

private def box217_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731073a47154708287317531))).map Grid.toRows)
private def box217_gram81_run24 : Option (Grid 12) := box217_gram81_run24Rows.map Grid.ofRows
private theorem box217_gram81_run24_eq : (box217_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731073a47154708287317531)) = box217_gram81_run24 := by decide +kernel

private theorem box217_gram81_run : box217_gram80_left.bind (run (encodedSigns sides) 32 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310) = box217_gram81_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310 box217_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 16 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a4 box217_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 8 0x73417130731073a471547082873175317540731043a673a47154708287317531 box217_gram81_run16_eq (box217_gram81_run24_eq)))

def box217_gram81 : Tree 12 := .close 32 0x73417130731073a471547082873175317540731043a673a47154708287317531643140317590a75043a6819573a463a473949083915380534351643150316310
private theorem box217_gram81_checked : box217_gram81.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram80_left = true :=
  Tree.checkToFrom_close_eq box217_gram81_run (by decide +kernel)

private def box217_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram80_right.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box217_gram82_run0 : Option (Grid 12) := box217_gram82_run0Rows.map Grid.ofRows
private theorem box217_gram82_run0_eq : (box217_gram80_right.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box217_gram82_run0 := by decide +kernel

private def box217_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053))).map Grid.toRows)
private def box217_gram82_run8 : Option (Grid 12) := box217_gram82_run8Rows.map Grid.ofRows
private theorem box217_gram82_run8_eq : (box217_gram82_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053)) = box217_gram82_run8 := by decide +kernel

private def box217_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a4715470828731))).map Grid.toRows)
private def box217_gram82_run16 : Option (Grid 12) := box217_gram82_run16Rows.map Grid.ofRows
private theorem box217_gram82_run16_eq : (box217_gram82_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a4715470828731)) = box217_gram82_run16 := by decide +kernel

private def box217_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a471547082873164314031))).map Grid.toRows)
private def box217_gram82_run24 : Option (Grid 12) := box217_gram82_run24Rows.map Grid.ofRows
private theorem box217_gram82_run24_eq : (box217_gram82_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a471547082873164314031)) = box217_gram82_run24 := by decide +kernel

private def box217_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540))).map Grid.toRows)
private def box217_gram82_run32 : Option (Grid 12) := box217_gram82_run32Rows.map Grid.ofRows
private theorem box217_gram82_run32_eq : (box217_gram82_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540)) = box217_gram82_run32 := by decide +kernel

private def box217_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540))).map Grid.toRows)
private def box217_gram82_run40 : Option (Grid 12) := box217_gram82_run40Rows.map Grid.ofRows
private theorem box217_gram82_run40_eq : (box217_gram82_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540)) = box217_gram82_run40 := by decide +kernel

private def box217_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram82_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540))).map Grid.toRows)
private def box217_gram82_run48 : Option (Grid 12) := box217_gram82_run48Rows.map Grid.ofRows
private theorem box217_gram82_run48_eq : (box217_gram82_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a173a953a14397507540)) = box217_gram82_run48 := by decide +kernel

private theorem box217_gram82_run : box217_gram80_right.bind (run (encodedSigns sides) 56 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310) = box217_gram82_run48 :=
  run_from_eq (encodedSigns sides) 8 48 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310 box217_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 40 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a4908381538053 box217_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 32 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a4715470828731 box217_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 24 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a471547082873164314031 box217_gram82_run24_eq (run_from_eq (encodedSigns sides) 8 16 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540 box217_gram82_run32_eq (run_from_eq (encodedSigns sides) 8 8 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540 box217_gram82_run40_eq (box217_gram82_run48_eq))))))

def box217_gram82 : Tree 12 := .close 56 0xa154a593a973a173a953a14397507540731073a4a5747154a793708275907540731071548793a9537082873140317540731043a673a47154708287316431403175907540731043a673a471547082873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box217_gram82_checked : box217_gram82.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram80_right = true :=
  Tree.checkToFrom_close_eq box217_gram82_run (by decide +kernel)

def box217_gram80 : Tree 12 := .split 10 0x43a6643143a66381a750918398538153a0535031 1 3 (81154245492295) box217_gram81 box217_gram82
private theorem box217_gram80_checked : box217_gram80.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram79_left = true :=
  Tree.checkToFrom_split_eq box217_gram80_run box217_gram80_left_eq box217_gram80_right_eq box217_gram81_checked box217_gram82_checked

private def box217_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram79_right.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381643191839083985381538053a1434351))).map Grid.toRows)
private def box217_gram83_run0 : Option (Grid 12) := box217_gram83_run0Rows.map Grid.ofRows
private theorem box217_gram83_run0_eq : (box217_gram79_right.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381643191839083985381538053a1434351)) = box217_gram83_run0 := by decide +kernel

private def box217_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run0.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381))).map Grid.toRows)
private def box217_gram83_run8 : Option (Grid 12) := box217_gram83_run8Rows.map Grid.ofRows
private theorem box217_gram83_run8_eq : (box217_gram83_run0.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381)) = box217_gram83_run8 := by decide +kernel

private def box217_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run8.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031))).map Grid.toRows)
private def box217_gram83_run16 : Option (Grid 12) := box217_gram83_run16Rows.map Grid.ofRows
private theorem box217_gram83_run16_eq : (box217_gram83_run8.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031)) = box217_gram83_run16 := by decide +kernel

private def box217_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run16.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a464317590))).map Grid.toRows)
private def box217_gram83_run24 : Option (Grid 12) := box217_gram83_run24Rows.map Grid.ofRows
private theorem box217_gram83_run24_eq : (box217_gram83_run16.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a464317590)) = box217_gram83_run24 := by decide +kernel

private def box217_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run24.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a4))).map Grid.toRows)
private def box217_gram83_run32 : Option (Grid 12) := box217_gram83_run32Rows.map Grid.ofRows
private theorem box217_gram83_run32_eq : (box217_gram83_run24.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a4)) = box217_gram83_run32 := by decide +kernel

private def box217_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run32.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a4))).map Grid.toRows)
private def box217_gram83_run40 : Option (Grid 12) := box217_gram83_run40Rows.map Grid.ofRows
private theorem box217_gram83_run40_eq : (box217_gram83_run32.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a4)) = box217_gram83_run40 := by decide +kernel

private def box217_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run40.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a4))).map Grid.toRows)
private def box217_gram83_run48 : Option (Grid 12) := box217_gram83_run48Rows.map Grid.ofRows
private theorem box217_gram83_run48_eq : (box217_gram83_run40.bind (run (encodedSigns sides) 8 0x43a673a463a47154805370825041873164314031759043a6819573a463a4)) = box217_gram83_run48 := by decide +kernel

private def box217_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_run48.bind (run (encodedSigns sides) 7 0x43a673a463a47154805370825041))).map Grid.toRows)
private def box217_gram83_run56 : Option (Grid 12) := box217_gram83_run56Rows.map Grid.ofRows
private theorem box217_gram83_run56_eq : (box217_gram83_run48.bind (run (encodedSigns sides) 7 0x43a673a463a47154805370825041)) = box217_gram83_run56 := by decide +kernel

private theorem box217_gram83_run : box217_gram79_right.bind (run (encodedSigns sides) 63 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381643191839083985381538053a1434351) = box217_gram83_run56 :=
  run_from_eq (encodedSigns sides) 8 55 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381643191839083985381538053a1434351 box217_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 47 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381 box217_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 39 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031 box217_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 31 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a464317590 box217_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 23 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a4 box217_gram83_run32_eq (run_from_eq (encodedSigns sides) 8 15 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a4 box217_gram83_run40_eq (run_from_eq (encodedSigns sides) 8 7 0x43a673a463a47154805370825041873164314031759043a6819573a463a4 box217_gram83_run48_eq (box217_gram83_run56_eq)))))))

private def box217_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram83_run56 0 0 1 3 (81154245492295) false).map Grid.toRows)
private def box217_gram83_left : Option (Grid 12) := box217_gram83_leftRows.map Grid.ofRows
private theorem box217_gram83_left_eq : splitChild? (encodedSigns sides) box217_gram83_run56 0 0 1 3 (81154245492295) false = box217_gram83_left := by decide +kernel

private def box217_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram83_run56 0 0 1 3 (81154245492295) true).map Grid.toRows)
private def box217_gram83_right : Option (Grid 12) := box217_gram83_rightRows.map Grid.ofRows
private theorem box217_gram83_right_eq : splitChild? (encodedSigns sides) box217_gram83_run56 0 0 1 3 (81154245492295) true = box217_gram83_right := by decide +kernel

private def box217_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_left.bind (run (encodedSigns sides) 8 0x96baa9b696a39683a953a643a5434351534164316310))).map Grid.toRows)
private def box217_gram84_run0 : Option (Grid 12) := box217_gram84_run0Rows.map Grid.ofRows
private theorem box217_gram84_run0_eq : (box217_gram83_left.bind (run (encodedSigns sides) 8 0x96baa9b696a39683a953a643a5434351534164316310)) = box217_gram84_run0 := by decide +kernel

private def box217_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram84_run0.bind (run (encodedSigns sides) 3 0x96baa9b696a3))).map Grid.toRows)
private def box217_gram84_run8 : Option (Grid 12) := box217_gram84_run8Rows.map Grid.ofRows
private theorem box217_gram84_run8_eq : (box217_gram84_run0.bind (run (encodedSigns sides) 3 0x96baa9b696a3)) = box217_gram84_run8 := by decide +kernel

private theorem box217_gram84_run : box217_gram83_left.bind (run (encodedSigns sides) 11 0x96baa9b696a39683a953a643a5434351534164316310) = box217_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x96baa9b696a39683a953a643a5434351534164316310 box217_gram84_run0_eq (box217_gram84_run8_eq)

def box217_gram84 : Tree 12 := .close 11 0x96baa9b696a39683a953a643a5434351534164316310
private theorem box217_gram84_checked : box217_gram84.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram83_left = true :=
  Tree.checkToFrom_close_eq box217_gram84_run (by decide +kernel)

private def box217_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram83_right.bind (run (encodedSigns sides) 8 0x743131707130731043a673a470a4a074715440737543a043708243518731753164314031713073106310))).map Grid.toRows)
private def box217_gram85_run0 : Option (Grid 12) := box217_gram85_run0Rows.map Grid.ofRows
private theorem box217_gram85_run0_eq : (box217_gram83_right.bind (run (encodedSigns sides) 8 0x743131707130731043a673a470a4a074715440737543a043708243518731753164314031713073106310)) = box217_gram85_run0 := by decide +kernel

private def box217_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram85_run0.bind (run (encodedSigns sides) 8 0x743131707130731043a673a470a4a074715440737543a0437082))).map Grid.toRows)
private def box217_gram85_run8 : Option (Grid 12) := box217_gram85_run8Rows.map Grid.ofRows
private theorem box217_gram85_run8_eq : (box217_gram85_run0.bind (run (encodedSigns sides) 8 0x743131707130731043a673a470a4a074715440737543a0437082)) = box217_gram85_run8 := by decide +kernel

private def box217_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram85_run8.bind (run (encodedSigns sides) 5 0x743131707130731043a6))).map Grid.toRows)
private def box217_gram85_run16 : Option (Grid 12) := box217_gram85_run16Rows.map Grid.ofRows
private theorem box217_gram85_run16_eq : (box217_gram85_run8.bind (run (encodedSigns sides) 5 0x743131707130731043a6)) = box217_gram85_run16 := by decide +kernel

private theorem box217_gram85_run : box217_gram83_right.bind (run (encodedSigns sides) 21 0x743131707130731043a673a470a4a074715440737543a043708243518731753164314031713073106310) = box217_gram85_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0x743131707130731043a673a470a4a074715440737543a043708243518731753164314031713073106310 box217_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 5 0x743131707130731043a673a470a4a074715440737543a0437082 box217_gram85_run8_eq (box217_gram85_run16_eq))

def box217_gram85 : Tree 12 := .close 21 0x743131707130731043a673a470a4a074715440737543a043708243518731753164314031713073106310
private theorem box217_gram85_checked : box217_gram85.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram83_right = true :=
  Tree.checkToFrom_close_eq box217_gram85_run (by decide +kernel)

def box217_gram83 : Tree 12 := .split 63 0x43a673a463a47154805370825041873164314031759043a6819573a463a49083917380537531643143a673a463a471547531643143a673a463a4643163a471547531643143a673a463a46431759043a663a4643163a45041a73164314031731043a663a47394643143a691536381643191839083985381538053a1434351 1 3 (81154245492295) box217_gram84 box217_gram85
private theorem box217_gram83_checked : box217_gram83.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram79_right = true :=
  Tree.checkToFrom_split_eq box217_gram83_run box217_gram83_left_eq box217_gram83_right_eq box217_gram84_checked box217_gram85_checked

def box217_gram79 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81754098004814) box217_gram80 box217_gram83
private theorem box217_gram79_checked : box217_gram79.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram78_left = true :=
  Tree.checkToFrom_split_eq box217_gram79_run box217_gram79_left_eq box217_gram79_right_eq box217_gram80_checked box217_gram83_checked

private def box217_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box217_gram86_run0 : Option (Grid 12) := box217_gram86_run0Rows.map Grid.ofRows
private theorem box217_gram86_run0_eq : (box217_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box217_gram86_run0 := by decide +kernel

private def box217_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram86_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box217_gram86_run8 : Option (Grid 12) := box217_gram86_run8Rows.map Grid.ofRows
private theorem box217_gram86_run8_eq : (box217_gram86_run0.bind (run (encodedSigns sides) 1 0x6381)) = box217_gram86_run8 := by decide +kernel

private theorem box217_gram86_run : box217_gram78_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box217_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box217_gram86_run0_eq (box217_gram86_run8_eq)

private def box217_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram86_run8 0 0 3 5 (-81754098004814) false).map Grid.toRows)
private def box217_gram86_left : Option (Grid 12) := box217_gram86_leftRows.map Grid.ofRows
private theorem box217_gram86_left_eq : splitChild? (encodedSigns sides) box217_gram86_run8 0 0 3 5 (-81754098004814) false = box217_gram86_left := by decide +kernel

private def box217_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram86_run8 0 0 3 5 (-81754098004814) true).map Grid.toRows)
private def box217_gram86_right : Option (Grid 12) := box217_gram86_rightRows.map Grid.ofRows
private theorem box217_gram86_right_eq : splitChild? (encodedSigns sides) box217_gram86_run8 0 0 3 5 (-81754098004814) true = box217_gram86_right := by decide +kernel

private def box217_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram86_left.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6a8939083a95398538053506164516531))).map Grid.toRows)
private def box217_gram87_run0 : Option (Grid 12) := box217_gram87_run0Rows.map Grid.ofRows
private theorem box217_gram87_run0_eq : (box217_gram86_left.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6a8939083a95398538053506164516531)) = box217_gram87_run0 := by decide +kernel

private def box217_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram87_run0.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6))).map Grid.toRows)
private def box217_gram87_run8 : Option (Grid 12) := box217_gram87_run8Rows.map Grid.ofRows
private theorem box217_gram87_run8_eq : (box217_gram87_run0.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6)) = box217_gram87_run8 := by decide +kernel

private def box217_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram87_run8.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450))).map Grid.toRows)
private def box217_gram87_run16 : Option (Grid 12) := box217_gram87_run16Rows.map Grid.ofRows
private theorem box217_gram87_run16_eq : (box217_gram87_run8.bind (run (encodedSigns sides) 8 0x7154945075407310409773a4715440317590a7509450)) = box217_gram87_run16 := by decide +kernel

private def box217_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram87_run16.bind (run (encodedSigns sides) 3 0x715494507540))).map Grid.toRows)
private def box217_gram87_run24 : Option (Grid 12) := box217_gram87_run24Rows.map Grid.ofRows
private theorem box217_gram87_run24_eq : (box217_gram87_run16.bind (run (encodedSigns sides) 3 0x715494507540)) = box217_gram87_run24 := by decide +kernel

private theorem box217_gram87_run : box217_gram86_left.bind (run (encodedSigns sides) 27 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6a8939083a95398538053506164516531) = box217_gram87_run24 :=
  run_from_eq (encodedSigns sides) 8 19 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6a8939083a95398538053506164516531 box217_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 11 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6 box217_gram87_run8_eq (run_from_eq (encodedSigns sides) 8 3 0x7154945075407310409773a4715440317590a7509450 box217_gram87_run16_eq (box217_gram87_run24_eq)))

private def box217_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram87_run24 0 0 1 3 (102432159742384) false).map Grid.toRows)
private def box217_gram87_left : Option (Grid 12) := box217_gram87_leftRows.map Grid.ofRows
private theorem box217_gram87_left_eq : splitChild? (encodedSigns sides) box217_gram87_run24 0 0 1 3 (102432159742384) false = box217_gram87_left := by decide +kernel

private def box217_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram87_run24 0 0 1 3 (102432159742384) true).map Grid.toRows)
private def box217_gram87_right : Option (Grid 12) := box217_gram87_rightRows.map Grid.ofRows
private theorem box217_gram87_right_eq : splitChild? (encodedSigns sides) box217_gram87_run24 0 0 1 3 (102432159742384) true = box217_gram87_right := by decide +kernel

private def box217_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram87_left.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310))).map Grid.toRows)
private def box217_gram88_run0 : Option (Grid 12) := box217_gram88_run0Rows.map Grid.ofRows
private theorem box217_gram88_run0_eq : (box217_gram87_left.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310)) = box217_gram88_run0 := by decide +kernel

private def box217_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run0.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a4658381637062))).map Grid.toRows)
private def box217_gram88_run8 : Option (Grid 12) := box217_gram88_run8Rows.map Grid.ofRows
private theorem box217_gram88_run8_eq : (box217_gram88_run0.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a4658381637062)) = box217_gram88_run8 := by decide +kernel

private def box217_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run8.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a47154658370626381506164517631403175909450))).map Grid.toRows)
private def box217_gram88_run16 : Option (Grid 12) := box217_gram88_run16Rows.map Grid.ofRows
private theorem box217_gram88_run16_eq : (box217_gram88_run8.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a47154658370626381506164517631403175909450)) = box217_gram88_run16 := by decide +kernel

private def box217_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run16.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583))).map Grid.toRows)
private def box217_gram88_run24 : Option (Grid 12) := box217_gram88_run24Rows.map Grid.ofRows
private theorem box217_gram88_run24_eq : (box217_gram88_run16.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583)) = box217_gram88_run24 := by decide +kernel

private def box217_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run24.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590))).map Grid.toRows)
private def box217_gram88_run32 : Option (Grid 12) := box217_gram88_run32Rows.map Grid.ofRows
private theorem box217_gram88_run32_eq : (box217_gram88_run24.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590)) = box217_gram88_run32 := by decide +kernel

private def box217_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run32.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094))).map Grid.toRows)
private def box217_gram88_run40 : Option (Grid 12) := box217_gram88_run40Rows.map Grid.ofRows
private theorem box217_gram88_run40_eq : (box217_gram88_run32.bind (run (encodedSigns sides) 8 0x97a37310a9b77154a793a953706276317590975075407310409773a57094)) = box217_gram88_run40 := by decide +kernel

private def box217_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram88_run40.bind (run (encodedSigns sides) 7 0x97a37310a9b77154a793a9537062))).map Grid.toRows)
private def box217_gram88_run48 : Option (Grid 12) := box217_gram88_run48Rows.map Grid.ofRows
private theorem box217_gram88_run48_eq : (box217_gram88_run40.bind (run (encodedSigns sides) 7 0x97a37310a9b77154a793a9537062)) = box217_gram88_run48 := by decide +kernel

private theorem box217_gram88_run : box217_gram87_left.bind (run (encodedSigns sides) 55 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310) = box217_gram88_run48 :=
  run_from_eq (encodedSigns sides) 8 47 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310 box217_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 39 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a4658381637062 box217_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 31 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a47154658370626381506164517631403175909450 box217_gram88_run16_eq (run_from_eq (encodedSigns sides) 8 23 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a471546583 box217_gram88_run24_eq (run_from_eq (encodedSigns sides) 8 15 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590 box217_gram88_run32_eq (run_from_eq (encodedSigns sides) 8 7 0x97a37310a9b77154a793a953706276317590975075407310409773a57094 box217_gram88_run40_eq (box217_gram88_run48_eq))))))

def box217_gram88 : Tree 12 := .close 55 0x97a37310a9b77154a793a953706276317590975075407310409773a57094a5747154a79370625061763140317590945075407310409743a673a4715465837062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310
private theorem box217_gram88_checked : box217_gram88.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram87_left = true :=
  Tree.checkToFrom_close_eq box217_gram88_run (by decide +kernel)

private def box217_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box217_gram89_run0 : Option (Grid 12) := box217_gram89_run0Rows.map Grid.ofRows
private theorem box217_gram89_run0_eq : (box217_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box217_gram89_run0 := by decide +kernel

private theorem box217_gram89_run : box217_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box217_gram89_run0 :=
  box217_gram89_run0_eq

def box217_gram89 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box217_gram89_checked : box217_gram89.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram87_right = true :=
  Tree.checkToFrom_close_eq box217_gram89_run (by decide +kernel)

def box217_gram87 : Tree 12 := .split 27 0x7154945075407310409773a4715440317590a7509450754043a650616451a031403165a843a6a8939083a95398538053506164516531 1 3 (102432159742384) box217_gram88 box217_gram89
private theorem box217_gram87_checked : box217_gram87.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram86_left = true :=
  Tree.checkToFrom_split_eq box217_gram87_run box217_gram87_left_eq box217_gram87_right_eq box217_gram88_checked box217_gram89_checked

private def box217_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box217_gram90_run0 : Option (Grid 12) := box217_gram90_run0Rows.map Grid.ofRows
private theorem box217_gram90_run0_eq : (box217_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box217_gram90_run0 := by decide +kernel

private theorem box217_gram90_run : box217_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box217_gram90_run0 :=
  box217_gram90_run0_eq

private def box217_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram90_run0 0 0 1 3 (102432159742384) false).map Grid.toRows)
private def box217_gram90_left : Option (Grid 12) := box217_gram90_leftRows.map Grid.ofRows
private theorem box217_gram90_left_eq : splitChild? (encodedSigns sides) box217_gram90_run0 0 0 1 3 (102432159742384) false = box217_gram90_left := by decide +kernel

private def box217_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram90_run0 0 0 1 3 (102432159742384) true).map Grid.toRows)
private def box217_gram90_right : Option (Grid 12) := box217_gram90_rightRows.map Grid.ofRows
private theorem box217_gram90_right_eq : splitChild? (encodedSigns sides) box217_gram90_run0 0 0 1 3 (102432159742384) true = box217_gram90_right := by decide +kernel

private def box217_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a470828731731043a673a48153805364514351653150316310))).map Grid.toRows)
private def box217_gram91_run0 : Option (Grid 12) := box217_gram91_run0Rows.map Grid.ofRows
private theorem box217_gram91_run0_eq : (box217_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a470828731731043a673a48153805364514351653150316310)) = box217_gram91_run0 := by decide +kernel

private def box217_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a470828731731043a6))).map Grid.toRows)
private def box217_gram91_run8 : Option (Grid 12) := box217_gram91_run8Rows.map Grid.ofRows
private theorem box217_gram91_run8_eq : (box217_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a470828731731043a6)) = box217_gram91_run8 := by decide +kernel

private theorem box217_gram91_run : box217_gram90_left.bind (run (encodedSigns sides) 16 0x73417130731073a470828731731043a673a48153805364514351653150316310) = box217_gram91_run8 :=
  run_from_eq (encodedSigns sides) 8 8 0x73417130731073a470828731731043a673a48153805364514351653150316310 box217_gram91_run0_eq (box217_gram91_run8_eq)

def box217_gram91 : Tree 12 := .close 16 0x73417130731073a470828731731043a673a48153805364514351653150316310
private theorem box217_gram91_checked : box217_gram91.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram90_left = true :=
  Tree.checkToFrom_close_eq box217_gram91_run (by decide +kernel)

private def box217_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box217_gram92_run0 : Option (Grid 12) := box217_gram92_run0Rows.map Grid.ofRows
private theorem box217_gram92_run0_eq : (box217_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box217_gram92_run0 := by decide +kernel

private theorem box217_gram92_run : box217_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box217_gram92_run0 :=
  box217_gram92_run0_eq

def box217_gram92 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box217_gram92_checked : box217_gram92.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram90_right = true :=
  Tree.checkToFrom_close_eq box217_gram92_run (by decide +kernel)

def box217_gram90 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102432159742384) box217_gram91 box217_gram92
private theorem box217_gram90_checked : box217_gram90.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram86_right = true :=
  Tree.checkToFrom_split_eq box217_gram90_run box217_gram90_left_eq box217_gram90_right_eq box217_gram91_checked box217_gram92_checked

def box217_gram86 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81754098004814) box217_gram87 box217_gram90
private theorem box217_gram86_checked : box217_gram86.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram78_right = true :=
  Tree.checkToFrom_split_eq box217_gram86_run box217_gram86_left_eq box217_gram86_right_eq box217_gram87_checked box217_gram90_checked

def box217_gram78 : Tree 12 := .split 1 0x9853 1 3 (91793202617340) box217_gram79 box217_gram86
theorem box217_gram78_checked : box217_gram78.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram68_right = true :=
  Tree.checkToFrom_split_eq box217_gram78_run box217_gram78_left_eq box217_gram78_right_eq box217_gram79_checked box217_gram86_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

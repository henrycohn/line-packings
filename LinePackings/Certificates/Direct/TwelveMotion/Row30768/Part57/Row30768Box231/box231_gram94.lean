module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

/-! # Motion replay on coherence interval 231
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box231_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram82_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box231_gram94_run0 : Option (Grid 12) := box231_gram94_run0Rows.map Grid.ofRows
private theorem box231_gram94_run0_eq : (box231_gram82_right.bind (run (encodedSigns sides) 1 0x9853)) = box231_gram94_run0 := by decide +kernel

private theorem box231_gram94_run : box231_gram82_right.bind (run (encodedSigns sides) 1 0x9853) = box231_gram94_run0 :=
  box231_gram94_run0_eq

private def box231_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram94_run0 0 0 1 3 (92078466193323) false).map Grid.toRows)
private def box231_gram94_left : Option (Grid 12) := box231_gram94_leftRows.map Grid.ofRows
private theorem box231_gram94_left_eq : splitChild? (encodedSigns sides) box231_gram94_run0 0 0 1 3 (92078466193323) false = box231_gram94_left := by decide +kernel

private def box231_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram94_run0 0 0 1 3 (92078466193323) true).map Grid.toRows)
private def box231_gram94_right : Option (Grid 12) := box231_gram94_rightRows.map Grid.ofRows
private theorem box231_gram94_right_eq : splitChild? (encodedSigns sides) box231_gram94_run0 0 0 1 3 (92078466193323) true = box231_gram94_right := by decide +kernel

private def box231_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box231_gram95_run0 : Option (Grid 12) := box231_gram95_run0Rows.map Grid.ofRows
private theorem box231_gram95_run0_eq : (box231_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box231_gram95_run0 := by decide +kernel

private theorem box231_gram95_run : box231_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box231_gram95_run0 :=
  box231_gram95_run0_eq

private def box231_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram95_run0 0 0 3 5 (-81883942986965) false).map Grid.toRows)
private def box231_gram95_left : Option (Grid 12) := box231_gram95_leftRows.map Grid.ofRows
private theorem box231_gram95_left_eq : splitChild? (encodedSigns sides) box231_gram95_run0 0 0 3 5 (-81883942986965) false = box231_gram95_left := by decide +kernel

private def box231_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram95_run0 0 0 3 5 (-81883942986965) true).map Grid.toRows)
private def box231_gram95_right : Option (Grid 12) := box231_gram95_rightRows.map Grid.ofRows
private theorem box231_gram95_right_eq : splitChild? (encodedSigns sides) box231_gram95_run0 0 0 3 5 (-81883942986965) true = box231_gram95_right := by decide +kernel

private def box231_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram95_left.bind (run (encodedSigns sides) 9 0x43a6643143a66381a7949183a95398538153))).map Grid.toRows)
private def box231_gram96_run0 : Option (Grid 12) := box231_gram96_run0Rows.map Grid.ofRows
private theorem box231_gram96_run0_eq : (box231_gram95_left.bind (run (encodedSigns sides) 9 0x43a6643143a66381a7949183a95398538153)) = box231_gram96_run0 := by decide +kernel

private theorem box231_gram96_run : box231_gram95_left.bind (run (encodedSigns sides) 9 0x43a6643143a66381a7949183a95398538153) = box231_gram96_run0 :=
  box231_gram96_run0_eq

private def box231_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram96_run0 0 0 1 3 (81548211421961) false).map Grid.toRows)
private def box231_gram96_left : Option (Grid 12) := box231_gram96_leftRows.map Grid.ofRows
private theorem box231_gram96_left_eq : splitChild? (encodedSigns sides) box231_gram96_run0 0 0 1 3 (81548211421961) false = box231_gram96_left := by decide +kernel

private def box231_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram96_run0 0 0 1 3 (81548211421961) true).map Grid.toRows)
private def box231_gram96_right : Option (Grid 12) := box231_gram96_rightRows.map Grid.ofRows
private theorem box231_gram96_right_eq : splitChild? (encodedSigns sides) box231_gram96_run0 0 0 1 3 (81548211421961) true = box231_gram96_right := by decide +kernel

private def box231_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram96_left.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a471549173805370825041873175316431403143a673a463a471548793a73175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box231_gram97_run0 : Option (Grid 12) := box231_gram97_run0Rows.map Grid.ofRows
private theorem box231_gram97_run0_eq : (box231_gram96_left.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a471549173805370825041873175316431403143a673a463a471548793a73175316431759043a6819573a473949083915380534351643150316310)) = box231_gram97_run0 := by decide +kernel

private def box231_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram97_run0.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6))).map Grid.toRows)
private def box231_gram97_run32 : Option (Grid 12) := box231_gram97_run32Rows.map Grid.ofRows
private theorem box231_gram97_run32_eq : (box231_gram97_run0.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6)) = box231_gram97_run32 := by decide +kernel

private def box231_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram97_run32.bind (run (encodedSigns sides) 28 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a47154))).map Grid.toRows)
private def box231_gram97_run64 : Option (Grid 12) := box231_gram97_run64Rows.map Grid.ofRows
private theorem box231_gram97_run64_eq : (box231_gram97_run32.bind (run (encodedSigns sides) 28 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a47154)) = box231_gram97_run64 := by decide +kernel

private theorem box231_gram97_run : box231_gram96_left.bind (run (encodedSigns sides) 92 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a471549173805370825041873175316431403143a673a463a471548793a73175316431759043a6819573a473949083915380534351643150316310) = box231_gram97_run64 :=
  run_from_eq (encodedSigns sides) 32 60 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a471549173805370825041873175316431403143a673a463a471548793a73175316431759043a6819573a473949083915380534351643150316310 box231_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 28 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6 box231_gram97_run32_eq (box231_gram97_run64_eq))

def box231_gram97 : Tree 12 := .close 92 0x31a771a4a174715475a3a793a173a953a1437130731043a673a4a5747154a793708287317531643175407130731043a6819573a463a4715491734073a953805371437082504187317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a471549173805370825041873175316431403143a673a463a471548793a73175316431759043a6819573a473949083915380534351643150316310
private theorem box231_gram97_checked : box231_gram97.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram96_left = true :=
  Tree.checkToFrom_close_eq box231_gram97_run (by decide +kernel)

private def box231_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a67062763164314031731043a6715464317590754070828731403173a47154a73143a66381643160317590908381538053a14363814351503173106310))).map Grid.toRows)
private def box231_gram98_run0 : Option (Grid 12) := box231_gram98_run0Rows.map Grid.ofRows
private theorem box231_gram98_run0_eq : (box231_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a67062763164314031731043a6715464317590754070828731403173a47154a73143a66381643160317590908381538053a14363814351503173106310)) = box231_gram98_run0 := by decide +kernel

private def box231_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540))).map Grid.toRows)
private def box231_gram98_run32 : Option (Grid 12) := box231_gram98_run32Rows.map Grid.ofRows
private theorem box231_gram98_run32_eq : (box231_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540)) = box231_gram98_run32 := by decide +kernel

private def box231_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram98_run32.bind (run (encodedSigns sides) 17 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154))).map Grid.toRows)
private def box231_gram98_run64 : Option (Grid 12) := box231_gram98_run64Rows.map Grid.ofRows
private theorem box231_gram98_run64_eq : (box231_gram98_run32.bind (run (encodedSigns sides) 17 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154)) = box231_gram98_run64 := by decide +kernel

private theorem box231_gram98_run : box231_gram96_right.bind (run (encodedSigns sides) 81 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a67062763164314031731043a6715464317590754070828731403173a47154a73143a66381643160317590908381538053a14363814351503173106310) = box231_gram98_run64 :=
  run_from_eq (encodedSigns sides) 32 49 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a67062763164314031731043a6715464317590754070828731403173a47154a73143a66381643160317590908381538053a14363814351503173106310 box231_gram98_run0_eq (run_from_eq (encodedSigns sides) 32 17 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540 box231_gram98_run32_eq (box231_gram98_run64_eq))

private def box231_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram98_run64 0 0 3 5 (-87182643529146) false).map Grid.toRows)
private def box231_gram98_left : Option (Grid 12) := box231_gram98_leftRows.map Grid.ofRows
private theorem box231_gram98_left_eq : splitChild? (encodedSigns sides) box231_gram98_run64 0 0 3 5 (-87182643529146) false = box231_gram98_left := by decide +kernel

private def box231_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram98_run64 0 0 3 5 (-87182643529146) true).map Grid.toRows)
private def box231_gram98_right : Option (Grid 12) := box231_gram98_rightRows.map Grid.ofRows
private theorem box231_gram98_right_eq : splitChild? (encodedSigns sides) box231_gram98_run64 0 0 3 5 (-87182643529146) true = box231_gram98_right := by decide +kernel

private def box231_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram98_left.bind (run (encodedSigns sides) 30 0x754175907540713097ba73a5a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310))).map Grid.toRows)
private def box231_gram99_run0 : Option (Grid 12) := box231_gram99_run0Rows.map Grid.ofRows
private theorem box231_gram99_run0_eq : (box231_gram98_left.bind (run (encodedSigns sides) 30 0x754175907540713097ba73a5a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310)) = box231_gram99_run0 := by decide +kernel

private theorem box231_gram99_run : box231_gram98_left.bind (run (encodedSigns sides) 30 0x754175907540713097ba73a5a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310) = box231_gram99_run0 :=
  box231_gram99_run0_eq

def box231_gram99 : Tree 12 := .close 30 0x754175907540713097ba73a5a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310
private theorem box231_gram99_checked : box231_gram99.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram98_left = true :=
  Tree.checkToFrom_close_eq box231_gram99_run (by decide +kernel)

private def box231_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram98_right.bind (run (encodedSigns sides) 15 0x5431437031707154708287317590819573a4908398539153805343515031))).map Grid.toRows)
private def box231_gram100_run0 : Option (Grid 12) := box231_gram100_run0Rows.map Grid.ofRows
private theorem box231_gram100_run0_eq : (box231_gram98_right.bind (run (encodedSigns sides) 15 0x5431437031707154708287317590819573a4908398539153805343515031)) = box231_gram100_run0 := by decide +kernel

private theorem box231_gram100_run : box231_gram98_right.bind (run (encodedSigns sides) 15 0x5431437031707154708287317590819573a4908398539153805343515031) = box231_gram100_run0 :=
  box231_gram100_run0_eq

def box231_gram100 : Tree 12 := .close 15 0x5431437031707154708287317590819573a4908398539153805343515031
private theorem box231_gram100_checked : box231_gram100.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram98_right = true :=
  Tree.checkToFrom_close_eq box231_gram100_run (by decide +kernel)

def box231_gram98 : Tree 12 := .split 81 0xa5747154a7938793a9537082759075407310715487937082759075407310a5747154a7938793a9537082759075407310a5747154a793879370627631759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a67062763164314031731043a6715464317590754070828731403173a47154a73143a66381643160317590908381538053a14363814351503173106310 3 5 (-87182643529146) box231_gram99 box231_gram100
private theorem box231_gram98_checked : box231_gram98.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram96_right = true :=
  Tree.checkToFrom_split_eq box231_gram98_run box231_gram98_left_eq box231_gram98_right_eq box231_gram99_checked box231_gram100_checked

def box231_gram96 : Tree 12 := .split 9 0x43a6643143a66381a7949183a95398538153 1 3 (81548211421961) box231_gram97 box231_gram98
private theorem box231_gram96_checked : box231_gram96.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram95_left = true :=
  Tree.checkToFrom_split_eq box231_gram96_run box231_gram96_left_eq box231_gram96_right_eq box231_gram97_checked box231_gram98_checked

private def box231_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram95_right.bind (run (encodedSigns sides) 23 0x43a671547531643173a4638143a681959153a7316431759073a4a794739491839083985381538053a14343515031))).map Grid.toRows)
private def box231_gram101_run0 : Option (Grid 12) := box231_gram101_run0Rows.map Grid.ofRows
private theorem box231_gram101_run0_eq : (box231_gram95_right.bind (run (encodedSigns sides) 23 0x43a671547531643173a4638143a681959153a7316431759073a4a794739491839083985381538053a14343515031)) = box231_gram101_run0 := by decide +kernel

private theorem box231_gram101_run : box231_gram95_right.bind (run (encodedSigns sides) 23 0x43a671547531643173a4638143a681959153a7316431759073a4a794739491839083985381538053a14343515031) = box231_gram101_run0 :=
  box231_gram101_run0_eq

private def box231_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram101_run0 0 0 1 3 (81548211421961) false).map Grid.toRows)
private def box231_gram101_left : Option (Grid 12) := box231_gram101_leftRows.map Grid.ofRows
private theorem box231_gram101_left_eq : splitChild? (encodedSigns sides) box231_gram101_run0 0 0 1 3 (81548211421961) false = box231_gram101_left := by decide +kernel

private def box231_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram101_run0 0 0 1 3 (81548211421961) true).map Grid.toRows)
private def box231_gram101_right : Option (Grid 12) := box231_gram101_rightRows.map Grid.ofRows
private theorem box231_gram101_right_eq : splitChild? (encodedSigns sides) box231_gram101_run0 0 0 1 3 (81548211421961) true = box231_gram101_right := by decide +kernel

private def box231_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310))).map Grid.toRows)
private def box231_gram102_run0 : Option (Grid 12) := box231_gram102_run0Rows.map Grid.ofRows
private theorem box231_gram102_run0_eq : (box231_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310)) = box231_gram102_run0 := by decide +kernel

private theorem box231_gram102_run : box231_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310) = box231_gram102_run0 :=
  box231_gram102_run0_eq

def box231_gram102 : Tree 12 := .close 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310
private theorem box231_gram102_checked : box231_gram102.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram101_left = true :=
  Tree.checkToFrom_close_eq box231_gram102_run (by decide +kernel)

private def box231_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram101_right.bind (run (encodedSigns sides) 21 0x743131707130731043a673a47154708287317531643143a673a487938153805363814351643150316310))).map Grid.toRows)
private def box231_gram103_run0 : Option (Grid 12) := box231_gram103_run0Rows.map Grid.ofRows
private theorem box231_gram103_run0_eq : (box231_gram101_right.bind (run (encodedSigns sides) 21 0x743131707130731043a673a47154708287317531643143a673a487938153805363814351643150316310)) = box231_gram103_run0 := by decide +kernel

private theorem box231_gram103_run : box231_gram101_right.bind (run (encodedSigns sides) 21 0x743131707130731043a673a47154708287317531643143a673a487938153805363814351643150316310) = box231_gram103_run0 :=
  box231_gram103_run0_eq

def box231_gram103 : Tree 12 := .close 21 0x743131707130731043a673a47154708287317531643143a673a487938153805363814351643150316310
private theorem box231_gram103_checked : box231_gram103.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram101_right = true :=
  Tree.checkToFrom_close_eq box231_gram103_run (by decide +kernel)

def box231_gram101 : Tree 12 := .split 23 0x43a671547531643173a4638143a681959153a7316431759073a4a794739491839083985381538053a14343515031 1 3 (81548211421961) box231_gram102 box231_gram103
private theorem box231_gram101_checked : box231_gram101.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram95_right = true :=
  Tree.checkToFrom_split_eq box231_gram101_run box231_gram101_left_eq box231_gram101_right_eq box231_gram102_checked box231_gram103_checked

def box231_gram95 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81883942986965) box231_gram96 box231_gram101
private theorem box231_gram95_checked : box231_gram95.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram94_left = true :=
  Tree.checkToFrom_split_eq box231_gram95_run box231_gram95_left_eq box231_gram95_right_eq box231_gram96_checked box231_gram101_checked

private def box231_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram94_right.bind (run (encodedSigns sides) 13 0xa73165a843a6a86363818163603163108095a985602121307310))).map Grid.toRows)
private def box231_gram104_run0 : Option (Grid 12) := box231_gram104_run0Rows.map Grid.ofRows
private theorem box231_gram104_run0_eq : (box231_gram94_right.bind (run (encodedSigns sides) 13 0xa73165a843a6a86363818163603163108095a985602121307310)) = box231_gram104_run0 := by decide +kernel

private theorem box231_gram104_run : box231_gram94_right.bind (run (encodedSigns sides) 13 0xa73165a843a6a86363818163603163108095a985602121307310) = box231_gram104_run0 :=
  box231_gram104_run0_eq

private def box231_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram104_run0 0 0 3 5 (-81883942986965) false).map Grid.toRows)
private def box231_gram104_left : Option (Grid 12) := box231_gram104_leftRows.map Grid.ofRows
private theorem box231_gram104_left_eq : splitChild? (encodedSigns sides) box231_gram104_run0 0 0 3 5 (-81883942986965) false = box231_gram104_left := by decide +kernel

private def box231_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram104_run0 0 0 3 5 (-81883942986965) true).map Grid.toRows)
private def box231_gram104_right : Option (Grid 12) := box231_gram104_rightRows.map Grid.ofRows
private theorem box231_gram104_right_eq : splitChild? (encodedSigns sides) box231_gram104_run0 0 0 3 5 (-81883942986965) true = box231_gram104_right := by decide +kernel

private def box231_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram104_left.bind (run (encodedSigns sides) 18 0x731071547590754050614031759065a873a4a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box231_gram105_run0 : Option (Grid 12) := box231_gram105_run0Rows.map Grid.ofRows
private theorem box231_gram105_run0_eq : (box231_gram104_left.bind (run (encodedSigns sides) 18 0x731071547590754050614031759065a873a4a8939083a9539853a1538053506143516531)) = box231_gram105_run0 := by decide +kernel

private theorem box231_gram105_run : box231_gram104_left.bind (run (encodedSigns sides) 18 0x731071547590754050614031759065a873a4a8939083a9539853a1538053506143516531) = box231_gram105_run0 :=
  box231_gram105_run0_eq

private def box231_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram105_run0 0 0 1 3 (102608720964685) false).map Grid.toRows)
private def box231_gram105_left : Option (Grid 12) := box231_gram105_leftRows.map Grid.ofRows
private theorem box231_gram105_left_eq : splitChild? (encodedSigns sides) box231_gram105_run0 0 0 1 3 (102608720964685) false = box231_gram105_left := by decide +kernel

private def box231_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram105_run0 0 0 1 3 (102608720964685) true).map Grid.toRows)
private def box231_gram105_right : Option (Grid 12) := box231_gram105_rightRows.map Grid.ofRows
private theorem box231_gram105_right_eq : splitChild? (encodedSigns sides) box231_gram105_run0 0 0 1 3 (102608720964685) true = box231_gram105_right := by decide +kernel

private def box231_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram105_left.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a564715470626451763140317590a750945075407310409743a6715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310))).map Grid.toRows)
private def box231_gram106_run0 : Option (Grid 12) := box231_gram106_run0Rows.map Grid.ofRows
private theorem box231_gram106_run0_eq : (box231_gram105_left.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a564715470626451763140317590a750945075407310409743a6715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310)) = box231_gram106_run0 := by decide +kernel

private def box231_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram106_run0.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a56471547062645176314031))).map Grid.toRows)
private def box231_gram106_run32 : Option (Grid 12) := box231_gram106_run32Rows.map Grid.ofRows
private theorem box231_gram106_run32_eq : (box231_gram106_run0.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a56471547062645176314031)) = box231_gram106_run32 := by decide +kernel

private def box231_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram106_run32.bind (run (encodedSigns sides) 12 0x731073bab3a9a9b7715497a3a793a9537062763175909750))).map Grid.toRows)
private def box231_gram106_run64 : Option (Grid 12) := box231_gram106_run64Rows.map Grid.ofRows
private theorem box231_gram106_run64_eq : (box231_gram106_run32.bind (run (encodedSigns sides) 12 0x731073bab3a9a9b7715497a3a793a9537062763175909750)) = box231_gram106_run64 := by decide +kernel

private theorem box231_gram106_run : box231_gram105_left.bind (run (encodedSigns sides) 76 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a564715470626451763140317590a750945075407310409743a6715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310) = box231_gram106_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a564715470626451763140317590a750945075407310409743a6715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310 box231_gram106_run0_eq (run_from_eq (encodedSigns sides) 32 12 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a56471547062645176314031 box231_gram106_run32_eq (box231_gram106_run64_eq))

def box231_gram106 : Tree 12 := .close 76 0x731073bab3a9a9b7715497a3a793a95370627631759097507540731073a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310409773a5a564715470626451763140317590a750945075407310409743a6715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310
private theorem box231_gram106_checked : box231_gram106.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram105_left = true :=
  Tree.checkToFrom_close_eq box231_gram106_run (by decide +kernel)

private def box231_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box231_gram107_run0 : Option (Grid 12) := box231_gram107_run0Rows.map Grid.ofRows
private theorem box231_gram107_run0_eq : (box231_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box231_gram107_run0 := by decide +kernel

private theorem box231_gram107_run : box231_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box231_gram107_run0 :=
  box231_gram107_run0_eq

def box231_gram107 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box231_gram107_checked : box231_gram107.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram105_right = true :=
  Tree.checkToFrom_close_eq box231_gram107_run (by decide +kernel)

def box231_gram105 : Tree 12 := .split 18 0x731071547590754050614031759065a873a4a8939083a9539853a1538053506143516531 1 3 (102608720964685) box231_gram106 box231_gram107
private theorem box231_gram105_checked : box231_gram105.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram104_left = true :=
  Tree.checkToFrom_split_eq box231_gram105_run box231_gram105_left_eq box231_gram105_right_eq box231_gram106_checked box231_gram107_checked

private def box231_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram104_right.bind (run (encodedSigns sides) 1 0x7590))).map Grid.toRows)
private def box231_gram108_run0 : Option (Grid 12) := box231_gram108_run0Rows.map Grid.ofRows
private theorem box231_gram108_run0_eq : (box231_gram104_right.bind (run (encodedSigns sides) 1 0x7590)) = box231_gram108_run0 := by decide +kernel

private theorem box231_gram108_run : box231_gram104_right.bind (run (encodedSigns sides) 1 0x7590) = box231_gram108_run0 :=
  box231_gram108_run0_eq

private def box231_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram108_run0 0 0 1 3 (102608720964685) false).map Grid.toRows)
private def box231_gram108_left : Option (Grid 12) := box231_gram108_leftRows.map Grid.ofRows
private theorem box231_gram108_left_eq : splitChild? (encodedSigns sides) box231_gram108_run0 0 0 1 3 (102608720964685) false = box231_gram108_left := by decide +kernel

private def box231_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram108_run0 0 0 1 3 (102608720964685) true).map Grid.toRows)
private def box231_gram108_right : Option (Grid 12) := box231_gram108_rightRows.map Grid.ofRows
private theorem box231_gram108_right_eq : splitChild? (encodedSigns sides) box231_gram108_run0 0 0 1 3 (102608720964685) true = box231_gram108_right := by decide +kernel

private def box231_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram108_left.bind (run (encodedSigns sides) 24 0x73417130731073a4714370627631731043a673a47643706276316431a75043a673a4a043645143516531503140316310))).map Grid.toRows)
private def box231_gram109_run0 : Option (Grid 12) := box231_gram109_run0Rows.map Grid.ofRows
private theorem box231_gram109_run0_eq : (box231_gram108_left.bind (run (encodedSigns sides) 24 0x73417130731073a4714370627631731043a673a47643706276316431a75043a673a4a043645143516531503140316310)) = box231_gram109_run0 := by decide +kernel

private theorem box231_gram109_run : box231_gram108_left.bind (run (encodedSigns sides) 24 0x73417130731073a4714370627631731043a673a47643706276316431a75043a673a4a043645143516531503140316310) = box231_gram109_run0 :=
  box231_gram109_run0_eq

def box231_gram109 : Tree 12 := .close 24 0x73417130731073a4714370627631731043a673a47643706276316431a75043a673a4a043645143516531503140316310
private theorem box231_gram109_checked : box231_gram109.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram108_left = true :=
  Tree.checkToFrom_close_eq box231_gram109_run (by decide +kernel)

private def box231_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box231_gram110_run0 : Option (Grid 12) := box231_gram110_run0Rows.map Grid.ofRows
private theorem box231_gram110_run0_eq : (box231_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box231_gram110_run0 := by decide +kernel

private theorem box231_gram110_run : box231_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box231_gram110_run0 :=
  box231_gram110_run0_eq

def box231_gram110 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box231_gram110_checked : box231_gram110.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram108_right = true :=
  Tree.checkToFrom_close_eq box231_gram110_run (by decide +kernel)

def box231_gram108 : Tree 12 := .split 1 0x7590 1 3 (102608720964685) box231_gram109 box231_gram110
private theorem box231_gram108_checked : box231_gram108.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram104_right = true :=
  Tree.checkToFrom_split_eq box231_gram108_run box231_gram108_left_eq box231_gram108_right_eq box231_gram109_checked box231_gram110_checked

def box231_gram104 : Tree 12 := .split 13 0xa73165a843a6a86363818163603163108095a985602121307310 3 5 (-81883942986965) box231_gram105 box231_gram108
private theorem box231_gram104_checked : box231_gram104.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram94_right = true :=
  Tree.checkToFrom_split_eq box231_gram104_run box231_gram104_left_eq box231_gram104_right_eq box231_gram105_checked box231_gram108_checked

def box231_gram94 : Tree 12 := .split 1 0x9853 1 3 (92078466193323) box231_gram95 box231_gram104
theorem box231_gram94_checked : box231_gram94.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram82_right = true :=
  Tree.checkToFrom_split_eq box231_gram94_run box231_gram94_left_eq box231_gram94_right_eq box231_gram95_checked box231_gram104_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

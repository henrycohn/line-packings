module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

/-! # Motion replay on coherence interval 225
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box225_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram78_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box225_gram88_run0 : Option (Grid 12) := box225_gram88_run0Rows.map Grid.ofRows
private theorem box225_gram88_run0_eq : (box225_gram78_right.bind (run (encodedSigns sides) 1 0x9853)) = box225_gram88_run0 := by decide +kernel

private theorem box225_gram88_run : box225_gram78_right.bind (run (encodedSigns sides) 1 0x9853) = box225_gram88_run0 :=
  box225_gram88_run0_eq

private def box225_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram88_run0 0 0 1 3 (91956577216615) false).map Grid.toRows)
private def box225_gram88_left : Option (Grid 12) := box225_gram88_leftRows.map Grid.ofRows
private theorem box225_gram88_left_eq : splitChild? (encodedSigns sides) box225_gram88_run0 0 0 1 3 (91956577216615) false = box225_gram88_left := by decide +kernel

private def box225_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram88_run0 0 0 1 3 (91956577216615) true).map Grid.toRows)
private def box225_gram88_right : Option (Grid 12) := box225_gram88_rightRows.map Grid.ofRows
private theorem box225_gram88_right_eq : splitChild? (encodedSigns sides) box225_gram88_run0 0 0 1 3 (91956577216615) true = box225_gram88_right := by decide +kernel

private def box225_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box225_gram89_run0 : Option (Grid 12) := box225_gram89_run0Rows.map Grid.ofRows
private theorem box225_gram89_run0_eq : (box225_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box225_gram89_run0 := by decide +kernel

private theorem box225_gram89_run : box225_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box225_gram89_run0 :=
  box225_gram89_run0_eq

private def box225_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram89_run0 0 0 3 5 (-81828617148934) false).map Grid.toRows)
private def box225_gram89_left : Option (Grid 12) := box225_gram89_leftRows.map Grid.ofRows
private theorem box225_gram89_left_eq : splitChild? (encodedSigns sides) box225_gram89_run0 0 0 3 5 (-81828617148934) false = box225_gram89_left := by decide +kernel

private def box225_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram89_run0 0 0 3 5 (-81828617148934) true).map Grid.toRows)
private def box225_gram89_right : Option (Grid 12) := box225_gram89_rightRows.map Grid.ofRows
private theorem box225_gram89_right_eq : splitChild? (encodedSigns sides) box225_gram89_run0 0 0 3 5 (-81828617148934) true = box225_gram89_right := by decide +kernel

private def box225_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram89_left.bind (run (encodedSigns sides) 9 0x43a664316381a7949183a9539853a1538153))).map Grid.toRows)
private def box225_gram90_run0 : Option (Grid 12) := box225_gram90_run0Rows.map Grid.ofRows
private theorem box225_gram90_run0_eq : (box225_gram89_left.bind (run (encodedSigns sides) 9 0x43a664316381a7949183a9539853a1538153)) = box225_gram90_run0 := by decide +kernel

private theorem box225_gram90_run : box225_gram89_left.bind (run (encodedSigns sides) 9 0x43a664316381a7949183a9539853a1538153) = box225_gram90_run0 :=
  box225_gram90_run0_eq

private def box225_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram90_run0 0 0 1 3 (81379645643883) false).map Grid.toRows)
private def box225_gram90_left : Option (Grid 12) := box225_gram90_leftRows.map Grid.ofRows
private theorem box225_gram90_left_eq : splitChild? (encodedSigns sides) box225_gram90_run0 0 0 1 3 (81379645643883) false = box225_gram90_left := by decide +kernel

private def box225_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram90_run0 0 0 1 3 (81379645643883) true).map Grid.toRows)
private def box225_gram90_right : Option (Grid 12) := box225_gram90_rightRows.map Grid.ofRows
private theorem box225_gram90_right_eq : splitChild? (encodedSigns sides) box225_gram90_run0 0 0 1 3 (81379645643883) true = box225_gram90_right := by decide +kernel

private def box225_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram90_left.bind (run (encodedSigns sides) 32 0x73417130731043a673a4715470828731753164317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box225_gram91_run0 : Option (Grid 12) := box225_gram91_run0Rows.map Grid.ofRows
private theorem box225_gram91_run0_eq : (box225_gram90_left.bind (run (encodedSigns sides) 32 0x73417130731043a673a4715470828731753164317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310)) = box225_gram91_run0 := by decide +kernel

private def box225_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram91_run0.bind (run (encodedSigns sides) 15 0x73417130731043a673a4715470828731753164317540731043a6819573a4))).map Grid.toRows)
private def box225_gram91_run32 : Option (Grid 12) := box225_gram91_run32Rows.map Grid.ofRows
private theorem box225_gram91_run32_eq : (box225_gram91_run0.bind (run (encodedSigns sides) 15 0x73417130731043a673a4715470828731753164317540731043a6819573a4)) = box225_gram91_run32 := by decide +kernel

private theorem box225_gram91_run : box225_gram90_left.bind (run (encodedSigns sides) 47 0x73417130731043a673a4715470828731753164317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310) = box225_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0x73417130731043a673a4715470828731753164317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310 box225_gram91_run0_eq (box225_gram91_run32_eq)

def box225_gram91 : Tree 12 := .close 47 0x73417130731043a673a4715470828731753164317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310
private theorem box225_gram91_checked : box225_gram91.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram90_left = true :=
  Tree.checkToFrom_close_eq box225_gram91_run (by decide +kernel)

private def box225_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram90_right.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731643140317590754043a673a471547082a73187316531643160314031759043a671547082638187316431759073a490838153805363814351a731503173106310))).map Grid.toRows)
private def box225_gram92_run0 : Option (Grid 12) := box225_gram92_run0Rows.map Grid.ofRows
private theorem box225_gram92_run0_eq : (box225_gram90_right.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731643140317590754043a673a471547082a73187316531643160314031759043a671547082638187316431759073a490838153805363814351a731503173106310)) = box225_gram92_run0 := by decide +kernel

private def box225_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram92_run0.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731))).map Grid.toRows)
private def box225_gram92_run32 : Option (Grid 12) := box225_gram92_run32Rows.map Grid.ofRows
private theorem box225_gram92_run32_eq : (box225_gram92_run0.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731)) = box225_gram92_run32 := by decide +kernel

private def box225_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram92_run32.bind (run (encodedSigns sides) 22 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a574))).map Grid.toRows)
private def box225_gram92_run64 : Option (Grid 12) := box225_gram92_run64Rows.map Grid.ofRows
private theorem box225_gram92_run64_eq : (box225_gram92_run32.bind (run (encodedSigns sides) 22 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a574)) = box225_gram92_run64 := by decide +kernel

private theorem box225_gram92_run : box225_gram90_right.bind (run (encodedSigns sides) 86 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731643140317590754043a673a471547082a73187316531643160314031759043a671547082638187316431759073a490838153805363814351a731503173106310) = box225_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731643140317590754043a673a471547082a73187316531643160314031759043a671547082638187316431759073a490838153805363814351a731503173106310 box225_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 22 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731 box225_gram92_run32_eq (box225_gram92_run64_eq))

def box225_gram92 : Tree 12 := .close 86 0xb3a7b39773a5a574b36497a375a3a793a95375907310b3a9b4a7a5747154a793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a9537082403175907540731043a6715487937062763175907540731073a4a564715470828731643140317590754043a673a471547082a73187316531643160314031759043a671547082638187316431759073a490838153805363814351a731503173106310
private theorem box225_gram92_checked : box225_gram92.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram90_right = true :=
  Tree.checkToFrom_close_eq box225_gram92_run (by decide +kernel)

def box225_gram90 : Tree 12 := .split 9 0x43a664316381a7949183a9539853a1538153 1 3 (81379645643883) box225_gram91 box225_gram92
private theorem box225_gram90_checked : box225_gram90.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram89_left = true :=
  Tree.checkToFrom_split_eq box225_gram90_run box225_gram90_left_eq box225_gram90_right_eq box225_gram91_checked box225_gram92_checked

private def box225_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram89_right.bind (run (encodedSigns sides) 25 0x43a6819573a47154643143a67531643143a691536381a7316431759073a4a794739491839083a95398538153805343515031))).map Grid.toRows)
private def box225_gram93_run0 : Option (Grid 12) := box225_gram93_run0Rows.map Grid.ofRows
private theorem box225_gram93_run0_eq : (box225_gram89_right.bind (run (encodedSigns sides) 25 0x43a6819573a47154643143a67531643143a691536381a7316431759073a4a794739491839083a95398538153805343515031)) = box225_gram93_run0 := by decide +kernel

private theorem box225_gram93_run : box225_gram89_right.bind (run (encodedSigns sides) 25 0x43a6819573a47154643143a67531643143a691536381a7316431759073a4a794739491839083a95398538153805343515031) = box225_gram93_run0 :=
  box225_gram93_run0_eq

private def box225_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram93_run0 0 0 1 3 (81379645643883) false).map Grid.toRows)
private def box225_gram93_left : Option (Grid 12) := box225_gram93_leftRows.map Grid.ofRows
private theorem box225_gram93_left_eq : splitChild? (encodedSigns sides) box225_gram93_run0 0 0 1 3 (81379645643883) false = box225_gram93_left := by decide +kernel

private def box225_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram93_run0 0 0 1 3 (81379645643883) true).map Grid.toRows)
private def box225_gram93_right : Option (Grid 12) := box225_gram93_rightRows.map Grid.ofRows
private theorem box225_gram93_right_eq : splitChild? (encodedSigns sides) box225_gram93_run0 0 0 1 3 (81379645643883) true = box225_gram93_right := by decide +kernel

private def box225_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram93_left.bind (run (encodedSigns sides) 22 0xa0744073a053a5437082534150418731403143a6819573a47394715491a38053a14343517531643150316310))).map Grid.toRows)
private def box225_gram94_run0 : Option (Grid 12) := box225_gram94_run0Rows.map Grid.ofRows
private theorem box225_gram94_run0_eq : (box225_gram93_left.bind (run (encodedSigns sides) 22 0xa0744073a053a5437082534150418731403143a6819573a47394715491a38053a14343517531643150316310)) = box225_gram94_run0 := by decide +kernel

private theorem box225_gram94_run : box225_gram93_left.bind (run (encodedSigns sides) 22 0xa0744073a053a5437082534150418731403143a6819573a47394715491a38053a14343517531643150316310) = box225_gram94_run0 :=
  box225_gram94_run0_eq

def box225_gram94 : Tree 12 := .close 22 0xa0744073a053a5437082534150418731403143a6819573a47394715491a38053a14343517531643150316310
private theorem box225_gram94_checked : box225_gram94.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram93_left = true :=
  Tree.checkToFrom_close_eq box225_gram94_run (by decide +kernel)

private def box225_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram93_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310))).map Grid.toRows)
private def box225_gram95_run0 : Option (Grid 12) := box225_gram95_run0Rows.map Grid.ofRows
private theorem box225_gram95_run0_eq : (box225_gram93_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310)) = box225_gram95_run0 := by decide +kernel

private theorem box225_gram95_run : box225_gram93_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310) = box225_gram95_run0 :=
  box225_gram95_run0_eq

def box225_gram95 : Tree 12 := .close 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310
private theorem box225_gram95_checked : box225_gram95.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram93_right = true :=
  Tree.checkToFrom_close_eq box225_gram95_run (by decide +kernel)

def box225_gram93 : Tree 12 := .split 25 0x43a6819573a47154643143a67531643143a691536381a7316431759073a4a794739491839083a95398538153805343515031 1 3 (81379645643883) box225_gram94 box225_gram95
private theorem box225_gram93_checked : box225_gram93.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram89_right = true :=
  Tree.checkToFrom_split_eq box225_gram93_run box225_gram93_left_eq box225_gram93_right_eq box225_gram94_checked box225_gram95_checked

def box225_gram89 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81828617148934) box225_gram90 box225_gram93
private theorem box225_gram89_checked : box225_gram89.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram88_left = true :=
  Tree.checkToFrom_split_eq box225_gram89_run box225_gram89_left_eq box225_gram89_right_eq box225_gram90_checked box225_gram93_checked

private def box225_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram88_right.bind (run (encodedSigns sides) 8 0x6531603163108095a985638160212130))).map Grid.toRows)
private def box225_gram96_run0 : Option (Grid 12) := box225_gram96_run0Rows.map Grid.ofRows
private theorem box225_gram96_run0_eq : (box225_gram88_right.bind (run (encodedSigns sides) 8 0x6531603163108095a985638160212130)) = box225_gram96_run0 := by decide +kernel

private theorem box225_gram96_run : box225_gram88_right.bind (run (encodedSigns sides) 8 0x6531603163108095a985638160212130) = box225_gram96_run0 :=
  box225_gram96_run0_eq

private def box225_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram96_run0 0 0 3 5 (-81828617148934) false).map Grid.toRows)
private def box225_gram96_left : Option (Grid 12) := box225_gram96_leftRows.map Grid.ofRows
private theorem box225_gram96_left_eq : splitChild? (encodedSigns sides) box225_gram96_run0 0 0 3 5 (-81828617148934) false = box225_gram96_left := by decide +kernel

private def box225_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram96_run0 0 0 3 5 (-81828617148934) true).map Grid.toRows)
private def box225_gram96_right : Option (Grid 12) := box225_gram96_rightRows.map Grid.ofRows
private theorem box225_gram96_right_eq : splitChild? (encodedSigns sides) box225_gram96_run0 0 0 3 5 (-81828617148934) true = box225_gram96_right := by decide +kernel

private def box225_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram96_left.bind (run (encodedSigns sides) 21 0x731073a471547590a750754043a650616451a0314031759065a8a8939083a95398538053506143516531))).map Grid.toRows)
private def box225_gram97_run0 : Option (Grid 12) := box225_gram97_run0Rows.map Grid.ofRows
private theorem box225_gram97_run0_eq : (box225_gram96_left.bind (run (encodedSigns sides) 21 0x731073a471547590a750754043a650616451a0314031759065a8a8939083a95398538053506143516531)) = box225_gram97_run0 := by decide +kernel

private theorem box225_gram97_run : box225_gram96_left.bind (run (encodedSigns sides) 21 0x731073a471547590a750754043a650616451a0314031759065a8a8939083a95398538053506143516531) = box225_gram97_run0 :=
  box225_gram97_run0_eq

private def box225_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram97_run0 0 0 1 3 (102533508789347) false).map Grid.toRows)
private def box225_gram97_left : Option (Grid 12) := box225_gram97_leftRows.map Grid.ofRows
private theorem box225_gram97_left_eq : splitChild? (encodedSigns sides) box225_gram97_run0 0 0 1 3 (102533508789347) false = box225_gram97_left := by decide +kernel

private def box225_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram97_run0 0 0 1 3 (102533508789347) true).map Grid.toRows)
private def box225_gram97_right : Option (Grid 12) := box225_gram97_rightRows.map Grid.ofRows
private theorem box225_gram97_right_eq : splitChild? (encodedSigns sides) box225_gram97_run0 0 0 1 3 (102533508789347) true = box225_gram97_right := by decide +kernel

private def box225_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram97_left.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061a731763175909450754073104097715465837062638176314031759094507540a18673a4816376435061645143518631653140316310))).map Grid.toRows)
private def box225_gram98_run0 : Option (Grid 12) := box225_gram98_run0Rows.map Grid.ofRows
private theorem box225_gram98_run0_eq : (box225_gram97_left.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061a731763175909450754073104097715465837062638176314031759094507540a18673a4816376435061645143518631653140316310)) = box225_gram98_run0 := by decide +kernel

private def box225_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram98_run0.bind (run (encodedSigns sides) 27 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310))).map Grid.toRows)
private def box225_gram98_run32 : Option (Grid 12) := box225_gram98_run32Rows.map Grid.ofRows
private theorem box225_gram98_run32_eq : (box225_gram98_run0.bind (run (encodedSigns sides) 27 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310)) = box225_gram98_run32 := by decide +kernel

private theorem box225_gram98_run : box225_gram97_left.bind (run (encodedSigns sides) 59 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061a731763175909450754073104097715465837062638176314031759094507540a18673a4816376435061645143518631653140316310) = box225_gram98_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061a731763175909450754073104097715465837062638176314031759094507540a18673a4816376435061645143518631653140316310 box225_gram98_run0_eq (box225_gram98_run32_eq)

def box225_gram98 : Tree 12 := .close 59 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061a731763175909450754073104097715465837062638176314031759094507540a18673a4816376435061645143518631653140316310
private theorem box225_gram98_checked : box225_gram98.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram97_left = true :=
  Tree.checkToFrom_close_eq box225_gram98_run (by decide +kernel)

private def box225_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box225_gram99_run0 : Option (Grid 12) := box225_gram99_run0Rows.map Grid.ofRows
private theorem box225_gram99_run0_eq : (box225_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box225_gram99_run0 := by decide +kernel

private theorem box225_gram99_run : box225_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box225_gram99_run0 :=
  box225_gram99_run0_eq

def box225_gram99 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box225_gram99_checked : box225_gram99.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram97_right = true :=
  Tree.checkToFrom_close_eq box225_gram99_run (by decide +kernel)

def box225_gram97 : Tree 12 := .split 21 0x731073a471547590a750754043a650616451a0314031759065a8a8939083a95398538053506143516531 1 3 (102533508789347) box225_gram98 box225_gram99
private theorem box225_gram97_checked : box225_gram97.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram96_left = true :=
  Tree.checkToFrom_split_eq box225_gram97_run box225_gram97_left_eq box225_gram97_right_eq box225_gram98_checked box225_gram99_checked

private def box225_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583))).map Grid.toRows)
private def box225_gram100_run0 : Option (Grid 12) := box225_gram100_run0Rows.map Grid.ofRows
private theorem box225_gram100_run0_eq : (box225_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583)) = box225_gram100_run0 := by decide +kernel

private theorem box225_gram100_run : box225_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583) = box225_gram100_run0 :=
  box225_gram100_run0_eq

private def box225_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram100_run0 0 0 1 3 (102533508789347) false).map Grid.toRows)
private def box225_gram100_left : Option (Grid 12) := box225_gram100_leftRows.map Grid.ofRows
private theorem box225_gram100_left_eq : splitChild? (encodedSigns sides) box225_gram100_run0 0 0 1 3 (102533508789347) false = box225_gram100_left := by decide +kernel

private def box225_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram100_run0 0 0 1 3 (102533508789347) true).map Grid.toRows)
private def box225_gram100_right : Option (Grid 12) := box225_gram100_rightRows.map Grid.ofRows
private theorem box225_gram100_right_eq : splitChild? (encodedSigns sides) box225_gram100_run0 0 0 1 3 (102533508789347) true = box225_gram100_right := by decide +kernel

private def box225_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram100_left.bind (run (encodedSigns sides) 32 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a163a04370626381763164314031a7507350754043a673a4908381638053a043645143516531503140316310))).map Grid.toRows)
private def box225_gram101_run0 : Option (Grid 12) := box225_gram101_run0Rows.map Grid.ofRows
private theorem box225_gram101_run0_eq : (box225_gram100_left.bind (run (encodedSigns sides) 32 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a163a04370626381763164314031a7507350754043a673a4908381638053a043645143516531503140316310)) = box225_gram101_run0 := by decide +kernel

private def box225_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram101_run0.bind (run (encodedSigns sides) 6 0x743143703170713073a470a4))).map Grid.toRows)
private def box225_gram101_run32 : Option (Grid 12) := box225_gram101_run32Rows.map Grid.ofRows
private theorem box225_gram101_run32_eq : (box225_gram101_run0.bind (run (encodedSigns sides) 6 0x743143703170713073a470a4)) = box225_gram101_run32 := by decide +kernel

private theorem box225_gram101_run : box225_gram100_left.bind (run (encodedSigns sides) 38 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a163a04370626381763164314031a7507350754043a673a4908381638053a043645143516531503140316310) = box225_gram101_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a163a04370626381763164314031a7507350754043a673a4908381638053a043645143516531503140316310 box225_gram101_run0_eq (box225_gram101_run32_eq)

def box225_gram101 : Tree 12 := .close 38 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a163a04370626381763164314031a7507350754043a673a4908381638053a043645143516531503140316310
private theorem box225_gram101_checked : box225_gram101.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram100_left = true :=
  Tree.checkToFrom_close_eq box225_gram101_run (by decide +kernel)

private def box225_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box225_gram102_run0 : Option (Grid 12) := box225_gram102_run0Rows.map Grid.ofRows
private theorem box225_gram102_run0_eq : (box225_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box225_gram102_run0 := by decide +kernel

private theorem box225_gram102_run : box225_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box225_gram102_run0 :=
  box225_gram102_run0_eq

def box225_gram102 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box225_gram102_checked : box225_gram102.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram100_right = true :=
  Tree.checkToFrom_close_eq box225_gram102_run (by decide +kernel)

def box225_gram100 : Tree 12 := .split 7 0xa75043a6a0535061645175906583 1 3 (102533508789347) box225_gram101 box225_gram102
private theorem box225_gram100_checked : box225_gram100.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram96_right = true :=
  Tree.checkToFrom_split_eq box225_gram100_run box225_gram100_left_eq box225_gram100_right_eq box225_gram101_checked box225_gram102_checked

def box225_gram96 : Tree 12 := .split 8 0x6531603163108095a985638160212130 3 5 (-81828617148934) box225_gram97 box225_gram100
private theorem box225_gram96_checked : box225_gram96.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram88_right = true :=
  Tree.checkToFrom_split_eq box225_gram96_run box225_gram96_left_eq box225_gram96_right_eq box225_gram97_checked box225_gram100_checked

def box225_gram88 : Tree 12 := .split 1 0x9853 1 3 (91956577216615) box225_gram89 box225_gram96
theorem box225_gram88_checked : box225_gram88.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram78_right = true :=
  Tree.checkToFrom_split_eq box225_gram88_run box225_gram88_left_eq box225_gram88_right_eq box225_gram89_checked box225_gram96_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

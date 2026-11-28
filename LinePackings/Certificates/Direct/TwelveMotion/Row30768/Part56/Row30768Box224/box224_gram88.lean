module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

/-! # Motion replay on coherence interval 224
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box224_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram78_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box224_gram88_run0 : Option (Grid 12) := box224_gram88_run0Rows.map Grid.ofRows
private theorem box224_gram88_run0_eq : (box224_gram78_right.bind (run (encodedSigns sides) 1 0x9853)) = box224_gram88_run0 := by decide +kernel

private theorem box224_gram88_run : box224_gram78_right.bind (run (encodedSigns sides) 1 0x9853) = box224_gram88_run0 :=
  box224_gram88_run0_eq

private def box224_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram88_run0 0 0 1 3 (91936208664289) false).map Grid.toRows)
private def box224_gram88_left : Option (Grid 12) := box224_gram88_leftRows.map Grid.ofRows
private theorem box224_gram88_left_eq : splitChild? (encodedSigns sides) box224_gram88_run0 0 0 1 3 (91936208664289) false = box224_gram88_left := by decide +kernel

private def box224_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram88_run0 0 0 1 3 (91936208664289) true).map Grid.toRows)
private def box224_gram88_right : Option (Grid 12) := box224_gram88_rightRows.map Grid.ofRows
private theorem box224_gram88_right_eq : splitChild? (encodedSigns sides) box224_gram88_run0 0 0 1 3 (91936208664289) true = box224_gram88_right := by decide +kernel

private def box224_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box224_gram89_run0 : Option (Grid 12) := box224_gram89_run0Rows.map Grid.ofRows
private theorem box224_gram89_run0_eq : (box224_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box224_gram89_run0 := by decide +kernel

private theorem box224_gram89_run : box224_gram88_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box224_gram89_run0 :=
  box224_gram89_run0_eq

private def box224_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram89_run0 0 0 3 5 (-81819349126356) false).map Grid.toRows)
private def box224_gram89_left : Option (Grid 12) := box224_gram89_leftRows.map Grid.ofRows
private theorem box224_gram89_left_eq : splitChild? (encodedSigns sides) box224_gram89_run0 0 0 3 5 (-81819349126356) false = box224_gram89_left := by decide +kernel

private def box224_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram89_run0 0 0 3 5 (-81819349126356) true).map Grid.toRows)
private def box224_gram89_right : Option (Grid 12) := box224_gram89_rightRows.map Grid.ofRows
private theorem box224_gram89_right_eq : splitChild? (encodedSigns sides) box224_gram89_run0 0 0 3 5 (-81819349126356) true = box224_gram89_right := by decide +kernel

private def box224_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram89_left.bind (run (encodedSigns sides) 15 0x43a6643143a6643143a66431a750638175909183908398538153a0535031))).map Grid.toRows)
private def box224_gram90_run0 : Option (Grid 12) := box224_gram90_run0Rows.map Grid.ofRows
private theorem box224_gram90_run0_eq : (box224_gram89_left.bind (run (encodedSigns sides) 15 0x43a6643143a6643143a66431a750638175909183908398538153a0535031)) = box224_gram90_run0 := by decide +kernel

private theorem box224_gram90_run : box224_gram89_left.bind (run (encodedSigns sides) 15 0x43a6643143a6643143a66431a750638175909183908398538153a0535031) = box224_gram90_run0 :=
  box224_gram90_run0_eq

private def box224_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram90_run0 0 0 1 3 (81351510798615) false).map Grid.toRows)
private def box224_gram90_left : Option (Grid 12) := box224_gram90_leftRows.map Grid.ofRows
private theorem box224_gram90_left_eq : splitChild? (encodedSigns sides) box224_gram90_run0 0 0 1 3 (81351510798615) false = box224_gram90_left := by decide +kernel

private def box224_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram90_run0 0 0 1 3 (81351510798615) true).map Grid.toRows)
private def box224_gram90_right : Option (Grid 12) := box224_gram90_rightRows.map Grid.ofRows
private theorem box224_gram90_right_eq : splitChild? (encodedSigns sides) box224_gram90_run0 0 0 1 3 (81351510798615) true = box224_gram90_right := by decide +kernel

private def box224_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram90_left.bind (run (encodedSigns sides) 32 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box224_gram91_run0 : Option (Grid 12) := box224_gram91_run0Rows.map Grid.ofRows
private theorem box224_gram91_run0_eq : (box224_gram90_left.bind (run (encodedSigns sides) 32 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310)) = box224_gram91_run0 := by decide +kernel

private def box224_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram91_run0.bind (run (encodedSigns sides) 20 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a471549173))).map Grid.toRows)
private def box224_gram91_run32 : Option (Grid 12) := box224_gram91_run32Rows.map Grid.ofRows
private theorem box224_gram91_run32_eq : (box224_gram91_run0.bind (run (encodedSigns sides) 20 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a471549173)) = box224_gram91_run32 := by decide +kernel

private theorem box224_gram91_run : box224_gram90_left.bind (run (encodedSigns sides) 52 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310) = box224_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 20 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310 box224_gram91_run0_eq (box224_gram91_run32_eq)

def box224_gram91 : Tree 12 := .close 52 0x704140313170713043a673a47154407370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310
private theorem box224_gram91_checked : box224_gram91.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram90_left = true :=
  Tree.checkToFrom_close_eq box224_gram91_run (by decide +kernel)

private def box224_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram90_right.bind (run (encodedSigns sides) 32 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731643140317590a75043a673a4908381538053638143516431503173106310))).map Grid.toRows)
private def box224_gram92_run0 : Option (Grid 12) := box224_gram92_run0Rows.map Grid.ofRows
private theorem box224_gram92_run0_eq : (box224_gram90_right.bind (run (encodedSigns sides) 32 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731643140317590a75043a673a4908381538053638143516431503173106310)) = box224_gram92_run0 := by decide +kernel

private def box224_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram92_run0.bind (run (encodedSigns sides) 32 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540))).map Grid.toRows)
private def box224_gram92_run32 : Option (Grid 12) := box224_gram92_run32Rows.map Grid.ofRows
private theorem box224_gram92_run32_eq : (box224_gram92_run0.bind (run (encodedSigns sides) 32 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540)) = box224_gram92_run32 := by decide +kernel

private def box224_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram92_run32.bind (run (encodedSigns sides) 22 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a953708275909750))).map Grid.toRows)
private def box224_gram92_run64 : Option (Grid 12) := box224_gram92_run64Rows.map Grid.ofRows
private theorem box224_gram92_run64_eq : (box224_gram92_run32.bind (run (encodedSigns sides) 22 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a953708275909750)) = box224_gram92_run64 := by decide +kernel

private theorem box224_gram92_run : box224_gram90_right.bind (run (encodedSigns sides) 86 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731643140317590a75043a673a4908381538053638143516431503173106310) = box224_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731643140317590a75043a673a4908381538053638143516431503173106310 box224_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 22 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540 box224_gram92_run32_eq (box224_gram92_run64_eq))

def box224_gram92 : Tree 12 := .close 86 0x743143703170713073bab3a9a9b7715497a375a3a793a95370827310a5747154a7938793a95370827590975075407310a5747154a7938793a9537082403175907540731073a4a574715487937062a731763175907540731043a673a47154a143708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731643140317590a75043a673a4908381538053638143516431503173106310
private theorem box224_gram92_checked : box224_gram92.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram90_right = true :=
  Tree.checkToFrom_close_eq box224_gram92_run (by decide +kernel)

def box224_gram90 : Tree 12 := .split 15 0x43a6643143a6643143a66431a750638175909183908398538153a0535031 1 3 (81351510798615) box224_gram91 box224_gram92
private theorem box224_gram90_checked : box224_gram90.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram89_left = true :=
  Tree.checkToFrom_split_eq box224_gram90_run box224_gram90_left_eq box224_gram90_right_eq box224_gram91_checked box224_gram92_checked

private def box224_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram89_right.bind (run (encodedSigns sides) 23 0x73a4715443a681957531643143a673a491536381a7316431759073a4a79473949183908381538053a14343515031))).map Grid.toRows)
private def box224_gram93_run0 : Option (Grid 12) := box224_gram93_run0Rows.map Grid.ofRows
private theorem box224_gram93_run0_eq : (box224_gram89_right.bind (run (encodedSigns sides) 23 0x73a4715443a681957531643143a673a491536381a7316431759073a4a79473949183908381538053a14343515031)) = box224_gram93_run0 := by decide +kernel

private theorem box224_gram93_run : box224_gram89_right.bind (run (encodedSigns sides) 23 0x73a4715443a681957531643143a673a491536381a7316431759073a4a79473949183908381538053a14343515031) = box224_gram93_run0 :=
  box224_gram93_run0_eq

private def box224_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram93_run0 0 0 1 3 (81351510798615) false).map Grid.toRows)
private def box224_gram93_left : Option (Grid 12) := box224_gram93_leftRows.map Grid.ofRows
private theorem box224_gram93_left_eq : splitChild? (encodedSigns sides) box224_gram93_run0 0 0 1 3 (81351510798615) false = box224_gram93_left := by decide +kernel

private def box224_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram93_run0 0 0 1 3 (81351510798615) true).map Grid.toRows)
private def box224_gram93_right : Option (Grid 12) := box224_gram93_rightRows.map Grid.ofRows
private theorem box224_gram93_right_eq : splitChild? (encodedSigns sides) box224_gram93_run0 0 0 1 3 (81351510798615) true = box224_gram93_right := by decide +kernel

private def box224_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram93_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310))).map Grid.toRows)
private def box224_gram94_run0 : Option (Grid 12) := box224_gram94_run0Rows.map Grid.ofRows
private theorem box224_gram94_run0_eq : (box224_gram93_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310)) = box224_gram94_run0 := by decide +kernel

private theorem box224_gram94_run : box224_gram93_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310) = box224_gram94_run0 :=
  box224_gram94_run0_eq

def box224_gram94 : Tree 12 := .close 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310
private theorem box224_gram94_checked : box224_gram94.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram93_left = true :=
  Tree.checkToFrom_close_eq box224_gram94_run (by decide +kernel)

private def box224_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram93_right.bind (run (encodedSigns sides) 20 0x731073a471547543708287317531731043a673a47154815380537082435187317531643150316310))).map Grid.toRows)
private def box224_gram95_run0 : Option (Grid 12) := box224_gram95_run0Rows.map Grid.ofRows
private theorem box224_gram95_run0_eq : (box224_gram93_right.bind (run (encodedSigns sides) 20 0x731073a471547543708287317531731043a673a47154815380537082435187317531643150316310)) = box224_gram95_run0 := by decide +kernel

private theorem box224_gram95_run : box224_gram93_right.bind (run (encodedSigns sides) 20 0x731073a471547543708287317531731043a673a47154815380537082435187317531643150316310) = box224_gram95_run0 :=
  box224_gram95_run0_eq

def box224_gram95 : Tree 12 := .close 20 0x731073a471547543708287317531731043a673a47154815380537082435187317531643150316310
private theorem box224_gram95_checked : box224_gram95.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram93_right = true :=
  Tree.checkToFrom_close_eq box224_gram95_run (by decide +kernel)

def box224_gram93 : Tree 12 := .split 23 0x73a4715443a681957531643143a673a491536381a7316431759073a4a79473949183908381538053a14343515031 1 3 (81351510798615) box224_gram94 box224_gram95
private theorem box224_gram93_checked : box224_gram93.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram89_right = true :=
  Tree.checkToFrom_split_eq box224_gram93_run box224_gram93_left_eq box224_gram93_right_eq box224_gram94_checked box224_gram95_checked

def box224_gram89 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81819349126356) box224_gram90 box224_gram93
private theorem box224_gram89_checked : box224_gram89.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram88_left = true :=
  Tree.checkToFrom_split_eq box224_gram89_run box224_gram89_left_eq box224_gram89_right_eq box224_gram90_checked box224_gram93_checked

private def box224_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram88_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box224_gram96_run0 : Option (Grid 12) := box224_gram96_run0Rows.map Grid.ofRows
private theorem box224_gram96_run0_eq : (box224_gram88_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130)) = box224_gram96_run0 := by decide +kernel

private theorem box224_gram96_run : box224_gram88_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box224_gram96_run0 :=
  box224_gram96_run0_eq

private def box224_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram96_run0 0 0 3 5 (-81819349126356) false).map Grid.toRows)
private def box224_gram96_left : Option (Grid 12) := box224_gram96_leftRows.map Grid.ofRows
private theorem box224_gram96_left_eq : splitChild? (encodedSigns sides) box224_gram96_run0 0 0 3 5 (-81819349126356) false = box224_gram96_left := by decide +kernel

private def box224_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram96_run0 0 0 3 5 (-81819349126356) true).map Grid.toRows)
private def box224_gram96_right : Option (Grid 12) := box224_gram96_rightRows.map Grid.ofRows
private theorem box224_gram96_right_eq : splitChild? (encodedSigns sides) box224_gram96_run0 0 0 3 5 (-81819349126356) true = box224_gram96_right := by decide +kernel

private def box224_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram96_left.bind (run (encodedSigns sides) 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box224_gram97_run0 : Option (Grid 12) := box224_gram97_run0Rows.map Grid.ofRows
private theorem box224_gram97_run0_eq : (box224_gram96_left.bind (run (encodedSigns sides) 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531)) = box224_gram97_run0 := by decide +kernel

private theorem box224_gram97_run : box224_gram96_left.bind (run (encodedSigns sides) 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531) = box224_gram97_run0 :=
  box224_gram97_run0_eq

private def box224_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram97_run0 0 0 1 3 (102520906529963) false).map Grid.toRows)
private def box224_gram97_left : Option (Grid 12) := box224_gram97_leftRows.map Grid.ofRows
private theorem box224_gram97_left_eq : splitChild? (encodedSigns sides) box224_gram97_run0 0 0 1 3 (102520906529963) false = box224_gram97_left := by decide +kernel

private def box224_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram97_run0 0 0 1 3 (102520906529963) true).map Grid.toRows)
private def box224_gram97_right : Option (Grid 12) := box224_gram97_rightRows.map Grid.ofRows
private theorem box224_gram97_right_eq : splitChild? (encodedSigns sides) box224_gram97_run0 0 0 1 3 (102520906529963) true = box224_gram97_right := by decide +kernel

private def box224_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram97_left.bind (run (encodedSigns sides) 32 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154658370626381a7317631759075407310409771547062506176314031759094507540a18673a46583816376437062506164514351863176316531603140316310))).map Grid.toRows)
private def box224_gram98_run0 : Option (Grid 12) := box224_gram98_run0Rows.map Grid.ofRows
private theorem box224_gram98_run0_eq : (box224_gram97_left.bind (run (encodedSigns sides) 32 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154658370626381a7317631759075407310409771547062506176314031759094507540a18673a46583816376437062506164514351863176316531603140316310)) = box224_gram98_run0 := by decide +kernel

private def box224_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram98_run0.bind (run (encodedSigns sides) 28 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154))).map Grid.toRows)
private def box224_gram98_run32 : Option (Grid 12) := box224_gram98_run32Rows.map Grid.ofRows
private theorem box224_gram98_run32_eq : (box224_gram98_run0.bind (run (encodedSigns sides) 28 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154)) = box224_gram98_run32 := by decide +kernel

private theorem box224_gram98_run : box224_gram97_left.bind (run (encodedSigns sides) 60 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154658370626381a7317631759075407310409771547062506176314031759094507540a18673a46583816376437062506164514351863176316531603140316310) = box224_gram98_run32 :=
  run_from_eq (encodedSigns sides) 32 28 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154658370626381a7317631759075407310409771547062506176314031759094507540a18673a46583816376437062506164514351863176316531603140316310 box224_gram98_run0_eq (box224_gram98_run32_eq)

def box224_gram98 : Tree 12 := .close 60 0x97a37310a9b77154a793a953706276317590975075407310409773a5a5747154a7937062506176317590945075407310409773a5a5747154658370626381a7317631759075407310409771547062506176314031759094507540a18673a46583816376437062506164514351863176316531603140316310
private theorem box224_gram98_checked : box224_gram98.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram97_left = true :=
  Tree.checkToFrom_close_eq box224_gram98_run (by decide +kernel)

private def box224_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box224_gram99_run0 : Option (Grid 12) := box224_gram99_run0Rows.map Grid.ofRows
private theorem box224_gram99_run0_eq : (box224_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box224_gram99_run0 := by decide +kernel

private theorem box224_gram99_run : box224_gram97_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box224_gram99_run0 :=
  box224_gram99_run0_eq

def box224_gram99 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box224_gram99_checked : box224_gram99.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram97_right = true :=
  Tree.checkToFrom_close_eq box224_gram99_run (by decide +kernel)

def box224_gram97 : Tree 12 := .split 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531 1 3 (102520906529963) box224_gram98 box224_gram99
private theorem box224_gram97_checked : box224_gram97.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram96_left = true :=
  Tree.checkToFrom_split_eq box224_gram97_run box224_gram97_left_eq box224_gram97_right_eq box224_gram98_checked box224_gram99_checked

private def box224_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583))).map Grid.toRows)
private def box224_gram100_run0 : Option (Grid 12) := box224_gram100_run0Rows.map Grid.ofRows
private theorem box224_gram100_run0_eq : (box224_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583)) = box224_gram100_run0 := by decide +kernel

private theorem box224_gram100_run : box224_gram96_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583) = box224_gram100_run0 :=
  box224_gram100_run0_eq

private def box224_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram100_run0 0 0 1 3 (102520906529963) false).map Grid.toRows)
private def box224_gram100_left : Option (Grid 12) := box224_gram100_leftRows.map Grid.ofRows
private theorem box224_gram100_left_eq : splitChild? (encodedSigns sides) box224_gram100_run0 0 0 1 3 (102520906529963) false = box224_gram100_left := by decide +kernel

private def box224_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram100_run0 0 0 1 3 (102520906529963) true).map Grid.toRows)
private def box224_gram100_right : Option (Grid 12) := box224_gram100_rightRows.map Grid.ofRows
private theorem box224_gram100_right_eq : splitChild? (encodedSigns sides) box224_gram100_run0 0 0 1 3 (102520906529963) true = box224_gram100_right := by decide +kernel

private def box224_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram100_left.bind (run (encodedSigns sides) 32 0x63213270317021707130731073a470a4a074715440732163a0437062328176314031759075407310321043a673a471a4a1632163a143706263813281763164314031a75073507540321043a673a4a56465839083816321638053a0433261645143516531503140316310))).map Grid.toRows)
private def box224_gram101_run0 : Option (Grid 12) := box224_gram101_run0Rows.map Grid.ofRows
private theorem box224_gram101_run0_eq : (box224_gram100_left.bind (run (encodedSigns sides) 32 0x63213270317021707130731073a470a4a074715440732163a0437062328176314031759075407310321043a673a471a4a1632163a143706263813281763164314031a75073507540321043a673a4a56465839083816321638053a0433261645143516531503140316310)) = box224_gram101_run0 := by decide +kernel

private def box224_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram101_run0.bind (run (encodedSigns sides) 21 0x63213270317021707130731073a470a4a074715440732163a04370623281763140317590754073103210))).map Grid.toRows)
private def box224_gram101_run32 : Option (Grid 12) := box224_gram101_run32Rows.map Grid.ofRows
private theorem box224_gram101_run32_eq : (box224_gram101_run0.bind (run (encodedSigns sides) 21 0x63213270317021707130731073a470a4a074715440732163a04370623281763140317590754073103210)) = box224_gram101_run32 := by decide +kernel

private theorem box224_gram101_run : box224_gram100_left.bind (run (encodedSigns sides) 53 0x63213270317021707130731073a470a4a074715440732163a0437062328176314031759075407310321043a673a471a4a1632163a143706263813281763164314031a75073507540321043a673a4a56465839083816321638053a0433261645143516531503140316310) = box224_gram101_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0x63213270317021707130731073a470a4a074715440732163a0437062328176314031759075407310321043a673a471a4a1632163a143706263813281763164314031a75073507540321043a673a4a56465839083816321638053a0433261645143516531503140316310 box224_gram101_run0_eq (box224_gram101_run32_eq)

def box224_gram101 : Tree 12 := .close 53 0x63213270317021707130731073a470a4a074715440732163a0437062328176314031759075407310321043a673a471a4a1632163a143706263813281763164314031a75073507540321043a673a4a56465839083816321638053a0433261645143516531503140316310
private theorem box224_gram101_checked : box224_gram101.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram100_left = true :=
  Tree.checkToFrom_close_eq box224_gram101_run (by decide +kernel)

private def box224_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box224_gram102_run0 : Option (Grid 12) := box224_gram102_run0Rows.map Grid.ofRows
private theorem box224_gram102_run0_eq : (box224_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box224_gram102_run0 := by decide +kernel

private theorem box224_gram102_run : box224_gram100_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box224_gram102_run0 :=
  box224_gram102_run0_eq

def box224_gram102 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box224_gram102_checked : box224_gram102.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram100_right = true :=
  Tree.checkToFrom_close_eq box224_gram102_run (by decide +kernel)

def box224_gram100 : Tree 12 := .split 7 0xa75043a6a0535061645175906583 1 3 (102520906529963) box224_gram101 box224_gram102
private theorem box224_gram100_checked : box224_gram100.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram96_right = true :=
  Tree.checkToFrom_split_eq box224_gram100_run box224_gram100_left_eq box224_gram100_right_eq box224_gram101_checked box224_gram102_checked

def box224_gram96 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81819349126356) box224_gram97 box224_gram100
private theorem box224_gram96_checked : box224_gram96.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram88_right = true :=
  Tree.checkToFrom_split_eq box224_gram96_run box224_gram96_left_eq box224_gram96_right_eq box224_gram97_checked box224_gram100_checked

def box224_gram88 : Tree 12 := .split 1 0x9853 1 3 (91936208664289) box224_gram89 box224_gram96
theorem box224_gram88_checked : box224_gram88.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram78_right = true :=
  Tree.checkToFrom_split_eq box224_gram88_run box224_gram88_left_eq box224_gram88_right_eq box224_gram89_checked box224_gram96_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

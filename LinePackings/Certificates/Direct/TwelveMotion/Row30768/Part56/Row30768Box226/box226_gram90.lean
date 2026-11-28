module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

/-! # Motion replay on coherence interval 226
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box226_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram78_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box226_gram90_run0 : Option (Grid 12) := box226_gram90_run0Rows.map Grid.ofRows
private theorem box226_gram90_run0_eq : (box226_gram78_right.bind (run (encodedSigns sides) 1 0x9853)) = box226_gram90_run0 := by decide +kernel

private theorem box226_gram90_run : box226_gram78_right.bind (run (encodedSigns sides) 1 0x9853) = box226_gram90_run0 :=
  box226_gram90_run0_eq

private def box226_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram90_run0 0 0 1 3 (91976930465782) false).map Grid.toRows)
private def box226_gram90_left : Option (Grid 12) := box226_gram90_leftRows.map Grid.ofRows
private theorem box226_gram90_left_eq : splitChild? (encodedSigns sides) box226_gram90_run0 0 0 1 3 (91976930465782) false = box226_gram90_left := by decide +kernel

private def box226_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram90_run0 0 0 1 3 (91976930465782) true).map Grid.toRows)
private def box226_gram90_right : Option (Grid 12) := box226_gram90_rightRows.map Grid.ofRows
private theorem box226_gram90_right_eq : splitChild? (encodedSigns sides) box226_gram90_run0 0 0 1 3 (91976930465782) true = box226_gram90_right := by decide +kernel

private def box226_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram90_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box226_gram91_run0 : Option (Grid 12) := box226_gram91_run0Rows.map Grid.ofRows
private theorem box226_gram91_run0_eq : (box226_gram90_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box226_gram91_run0 := by decide +kernel

private theorem box226_gram91_run : box226_gram90_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box226_gram91_run0 :=
  box226_gram91_run0_eq

private def box226_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram91_run0 0 0 3 5 (-81837871747146) false).map Grid.toRows)
private def box226_gram91_left : Option (Grid 12) := box226_gram91_leftRows.map Grid.ofRows
private theorem box226_gram91_left_eq : splitChild? (encodedSigns sides) box226_gram91_run0 0 0 3 5 (-81837871747146) false = box226_gram91_left := by decide +kernel

private def box226_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram91_run0 0 0 3 5 (-81837871747146) true).map Grid.toRows)
private def box226_gram91_right : Option (Grid 12) := box226_gram91_rightRows.map Grid.ofRows
private theorem box226_gram91_right_eq : splitChild? (encodedSigns sides) box226_gram91_run0 0 0 3 5 (-81837871747146) true = box226_gram91_right := by decide +kernel

private def box226_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram91_left.bind (run (encodedSigns sides) 16 0x43a6643143a6643143a664316381a75075909183908398538153a05380535031))).map Grid.toRows)
private def box226_gram92_run0 : Option (Grid 12) := box226_gram92_run0Rows.map Grid.ofRows
private theorem box226_gram92_run0_eq : (box226_gram91_left.bind (run (encodedSigns sides) 16 0x43a6643143a6643143a664316381a75075909183908398538153a05380535031)) = box226_gram92_run0 := by decide +kernel

private theorem box226_gram92_run : box226_gram91_left.bind (run (encodedSigns sides) 16 0x43a6643143a6643143a664316381a75075909183908398538153a05380535031) = box226_gram92_run0 :=
  box226_gram92_run0_eq

private def box226_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram92_run0 0 0 1 3 (81407768942274) false).map Grid.toRows)
private def box226_gram92_left : Option (Grid 12) := box226_gram92_leftRows.map Grid.ofRows
private theorem box226_gram92_left_eq : splitChild? (encodedSigns sides) box226_gram92_run0 0 0 1 3 (81407768942274) false = box226_gram92_left := by decide +kernel

private def box226_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram92_run0 0 0 1 3 (81407768942274) true).map Grid.toRows)
private def box226_gram92_right : Option (Grid 12) := box226_gram92_rightRows.map Grid.ofRows
private theorem box226_gram92_right_eq : splitChild? (encodedSigns sides) box226_gram92_run0 0 0 1 3 (81407768942274) true = box226_gram92_right := by decide +kernel

private def box226_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram92_left.bind (run (encodedSigns sides) 32 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a47394915380534351643150316310))).map Grid.toRows)
private def box226_gram93_run0 : Option (Grid 12) := box226_gram93_run0Rows.map Grid.ofRows
private theorem box226_gram93_run0_eq : (box226_gram92_left.bind (run (encodedSigns sides) 32 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a47394915380534351643150316310)) = box226_gram93_run0 := by decide +kernel

private def box226_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram93_run0.bind (run (encodedSigns sides) 22 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a4))).map Grid.toRows)
private def box226_gram93_run32 : Option (Grid 12) := box226_gram93_run32Rows.map Grid.ofRows
private theorem box226_gram93_run32_eq : (box226_gram93_run0.bind (run (encodedSigns sides) 22 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a4)) = box226_gram93_run32 := by decide +kernel

private theorem box226_gram93_run : box226_gram92_left.bind (run (encodedSigns sides) 54 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a47394915380534351643150316310) = box226_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a47394915380534351643150316310 box226_gram93_run0_eq (box226_gram93_run32_eq)

def box226_gram93 : Tree 12 := .close 54 0x1073714370824371734187317130731043a6819573a47154917370828731753164317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a47394915380534351643150316310
private theorem box226_gram93_checked : box226_gram93.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram92_left = true :=
  Tree.checkToFrom_close_eq box226_gram93_run (by decide +kernel)

private def box226_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram92_right.bind (run (encodedSigns sides) 32 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box226_gram94_run0 : Option (Grid 12) := box226_gram94_run0Rows.map Grid.ofRows
private theorem box226_gram94_run0_eq : (box226_gram92_right.bind (run (encodedSigns sides) 32 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box226_gram94_run0 := by decide +kernel

private def box226_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram94_run0.bind (run (encodedSigns sides) 32 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a47154708287316431403175907540))).map Grid.toRows)
private def box226_gram94_run32 : Option (Grid 12) := box226_gram94_run32Rows.map Grid.ofRows
private theorem box226_gram94_run32_eq : (box226_gram94_run0.bind (run (encodedSigns sides) 32 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a47154708287316431403175907540)) = box226_gram94_run32 := by decide +kernel

private def box226_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram94_run32.bind (run (encodedSigns sides) 26 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793))).map Grid.toRows)
private def box226_gram94_run64 : Option (Grid 12) := box226_gram94_run64Rows.map Grid.ofRows
private theorem box226_gram94_run64_eq : (box226_gram94_run32.bind (run (encodedSigns sides) 26 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793)) = box226_gram94_run64 := by decide +kernel

private theorem box226_gram94_run : box226_gram92_right.bind (run (encodedSigns sides) 90 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310) = box226_gram94_run64 :=
  run_from_eq (encodedSigns sides) 32 58 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310 box226_gram94_run0_eq (run_from_eq (encodedSigns sides) 32 26 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a47154708287316431403175907540 box226_gram94_run32_eq (box226_gram94_run64_eq))

def box226_gram94 : Tree 12 := .close 90 0xba9797a3a793a9537310a574715475a3a793a953708275907310a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a47154879370627631403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box226_gram94_checked : box226_gram94.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram92_right = true :=
  Tree.checkToFrom_close_eq box226_gram94_run (by decide +kernel)

def box226_gram92 : Tree 12 := .split 16 0x43a6643143a6643143a664316381a75075909183908398538153a05380535031 1 3 (81407768942274) box226_gram93 box226_gram94
private theorem box226_gram92_checked : box226_gram92.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram91_left = true :=
  Tree.checkToFrom_split_eq box226_gram92_run box226_gram92_left_eq box226_gram92_right_eq box226_gram93_checked box226_gram94_checked

private def box226_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram91_right.bind (run (encodedSigns sides) 30 0x819573a49173638143a6819573a471547531643143a673a4a731643143a673a49153638164317590a75073949183908398538153a053805343515031))).map Grid.toRows)
private def box226_gram95_run0 : Option (Grid 12) := box226_gram95_run0Rows.map Grid.ofRows
private theorem box226_gram95_run0_eq : (box226_gram91_right.bind (run (encodedSigns sides) 30 0x819573a49173638143a6819573a471547531643143a673a4a731643143a673a49153638164317590a75073949183908398538153a053805343515031)) = box226_gram95_run0 := by decide +kernel

private theorem box226_gram95_run : box226_gram91_right.bind (run (encodedSigns sides) 30 0x819573a49173638143a6819573a471547531643143a673a4a731643143a673a49153638164317590a75073949183908398538153a053805343515031) = box226_gram95_run0 :=
  box226_gram95_run0_eq

private def box226_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram95_run0 0 0 1 3 (81407768942274) false).map Grid.toRows)
private def box226_gram95_left : Option (Grid 12) := box226_gram95_leftRows.map Grid.ofRows
private theorem box226_gram95_left_eq : splitChild? (encodedSigns sides) box226_gram95_run0 0 0 1 3 (81407768942274) false = box226_gram95_left := by decide +kernel

private def box226_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram95_run0 0 0 1 3 (81407768942274) true).map Grid.toRows)
private def box226_gram95_right : Option (Grid 12) := box226_gram95_rightRows.map Grid.ofRows
private theorem box226_gram95_right_eq : splitChild? (encodedSigns sides) box226_gram95_run0 0 0 1 3 (81407768942274) true = box226_gram95_right := by decide +kernel

private def box226_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram95_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310))).map Grid.toRows)
private def box226_gram96_run0 : Option (Grid 12) := box226_gram96_run0Rows.map Grid.ofRows
private theorem box226_gram96_run0_eq : (box226_gram95_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310)) = box226_gram96_run0 := by decide +kernel

private theorem box226_gram96_run : box226_gram95_left.bind (run (encodedSigns sides) 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310) = box226_gram96_run0 :=
  box226_gram96_run0_eq

def box226_gram96 : Tree 12 := .close 23 0xa0744073a04370828731403143a6819573a47394715491a3a95391538053a543a143945143517531643150316310
private theorem box226_gram96_checked : box226_gram96.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram95_left = true :=
  Tree.checkToFrom_close_eq box226_gram96_run (by decide +kernel)

private def box226_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram95_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310))).map Grid.toRows)
private def box226_gram97_run0 : Option (Grid 12) := box226_gram97_run0Rows.map Grid.ofRows
private theorem box226_gram97_run0_eq : (box226_gram95_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310)) = box226_gram97_run0 := by decide +kernel

private theorem box226_gram97_run : box226_gram95_right.bind (run (encodedSigns sides) 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310) = box226_gram97_run0 :=
  box226_gram97_run0_eq

def box226_gram97 : Tree 12 := .close 22 0x731073a471547543708287317531731043a6819573a471549173915380537082435187317531643150316310
private theorem box226_gram97_checked : box226_gram97.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram95_right = true :=
  Tree.checkToFrom_close_eq box226_gram97_run (by decide +kernel)

def box226_gram95 : Tree 12 := .split 30 0x819573a49173638143a6819573a471547531643143a673a4a731643143a673a49153638164317590a75073949183908398538153a053805343515031 1 3 (81407768942274) box226_gram96 box226_gram97
private theorem box226_gram95_checked : box226_gram95.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram91_right = true :=
  Tree.checkToFrom_split_eq box226_gram95_run box226_gram95_left_eq box226_gram95_right_eq box226_gram96_checked box226_gram97_checked

def box226_gram91 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81837871747146) box226_gram92 box226_gram95
private theorem box226_gram91_checked : box226_gram91.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram90_left = true :=
  Tree.checkToFrom_split_eq box226_gram91_run box226_gram91_left_eq box226_gram91_right_eq box226_gram92_checked box226_gram95_checked

private def box226_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram90_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box226_gram98_run0 : Option (Grid 12) := box226_gram98_run0Rows.map Grid.ofRows
private theorem box226_gram98_run0_eq : (box226_gram90_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130)) = box226_gram98_run0 := by decide +kernel

private theorem box226_gram98_run : box226_gram90_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box226_gram98_run0 :=
  box226_gram98_run0_eq

private def box226_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram98_run0 0 0 3 5 (-81837871747146) false).map Grid.toRows)
private def box226_gram98_left : Option (Grid 12) := box226_gram98_leftRows.map Grid.ofRows
private theorem box226_gram98_left_eq : splitChild? (encodedSigns sides) box226_gram98_run0 0 0 3 5 (-81837871747146) false = box226_gram98_left := by decide +kernel

private def box226_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram98_run0 0 0 3 5 (-81837871747146) true).map Grid.toRows)
private def box226_gram98_right : Option (Grid 12) := box226_gram98_rightRows.map Grid.ofRows
private theorem box226_gram98_right_eq : splitChild? (encodedSigns sides) box226_gram98_run0 0 0 3 5 (-81837871747146) true = box226_gram98_right := by decide +kernel

private def box226_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram98_left.bind (run (encodedSigns sides) 22 0x731073a471547590a750754043a650616451a0314031759065a843a6a8939083a95398538053506164516531))).map Grid.toRows)
private def box226_gram99_run0 : Option (Grid 12) := box226_gram99_run0Rows.map Grid.ofRows
private theorem box226_gram99_run0_eq : (box226_gram98_left.bind (run (encodedSigns sides) 22 0x731073a471547590a750754043a650616451a0314031759065a843a6a8939083a95398538053506164516531)) = box226_gram99_run0 := by decide +kernel

private theorem box226_gram99_run : box226_gram98_left.bind (run (encodedSigns sides) 22 0x731073a471547590a750754043a650616451a0314031759065a843a6a8939083a95398538053506164516531) = box226_gram99_run0 :=
  box226_gram99_run0_eq

private def box226_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram99_run0 0 0 1 3 (102546091989290) false).map Grid.toRows)
private def box226_gram99_left : Option (Grid 12) := box226_gram99_leftRows.map Grid.ofRows
private theorem box226_gram99_left_eq : splitChild? (encodedSigns sides) box226_gram99_run0 0 0 1 3 (102546091989290) false = box226_gram99_left := by decide +kernel

private def box226_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram99_run0 0 0 1 3 (102546091989290) true).map Grid.toRows)
private def box226_gram99_right : Option (Grid 12) := box226_gram99_rightRows.map Grid.ofRows
private theorem box226_gram99_right_eq : splitChild? (encodedSigns sides) box226_gram99_run0 0 0 1 3 (102546091989290) true = box226_gram99_right := by decide +kernel

private def box226_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram99_left.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a571547062506176317590a7509450754073104097715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310))).map Grid.toRows)
private def box226_gram100_run0 : Option (Grid 12) := box226_gram100_run0Rows.map Grid.ofRows
private theorem box226_gram100_run0_eq : (box226_gram99_left.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a571547062506176317590a7509450754073104097715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310)) = box226_gram100_run0 := by decide +kernel

private def box226_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram100_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061))).map Grid.toRows)
private def box226_gram100_run32 : Option (Grid 12) := box226_gram100_run32Rows.map Grid.ofRows
private theorem box226_gram100_run32_eq : (box226_gram100_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a5715470625061)) = box226_gram100_run32 := by decide +kernel

private theorem box226_gram100_run : box226_gram99_left.bind (run (encodedSigns sides) 64 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a571547062506176317590a7509450754073104097715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310) = box226_gram100_run32 :=
  run_from_eq (encodedSigns sides) 32 32 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a571547062506176317590a7509450754073104097715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310 box226_gram100_run0_eq (box226_gram100_run32_eq)

def box226_gram100 : Tree 12 := .close 64 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590945075407310409773a571547062506176317590a7509450754073104097715465837062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310
private theorem box226_gram100_checked : box226_gram100.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram99_left = true :=
  Tree.checkToFrom_close_eq box226_gram100_run (by decide +kernel)

private def box226_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram99_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box226_gram101_run0 : Option (Grid 12) := box226_gram101_run0Rows.map Grid.ofRows
private theorem box226_gram101_run0_eq : (box226_gram99_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box226_gram101_run0 := by decide +kernel

private theorem box226_gram101_run : box226_gram99_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box226_gram101_run0 :=
  box226_gram101_run0_eq

def box226_gram101 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box226_gram101_checked : box226_gram101.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram99_right = true :=
  Tree.checkToFrom_close_eq box226_gram101_run (by decide +kernel)

def box226_gram99 : Tree 12 := .split 22 0x731073a471547590a750754043a650616451a0314031759065a843a6a8939083a95398538053506164516531 1 3 (102546091989290) box226_gram100 box226_gram101
private theorem box226_gram99_checked : box226_gram99.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram98_left = true :=
  Tree.checkToFrom_split_eq box226_gram99_run box226_gram99_left_eq box226_gram99_right_eq box226_gram100_checked box226_gram101_checked

private def box226_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram98_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583))).map Grid.toRows)
private def box226_gram102_run0 : Option (Grid 12) := box226_gram102_run0Rows.map Grid.ofRows
private theorem box226_gram102_run0_eq : (box226_gram98_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583)) = box226_gram102_run0 := by decide +kernel

private theorem box226_gram102_run : box226_gram98_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583) = box226_gram102_run0 :=
  box226_gram102_run0_eq

private def box226_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram102_run0 0 0 1 3 (102546091989290) false).map Grid.toRows)
private def box226_gram102_left : Option (Grid 12) := box226_gram102_leftRows.map Grid.ofRows
private theorem box226_gram102_left_eq : splitChild? (encodedSigns sides) box226_gram102_run0 0 0 1 3 (102546091989290) false = box226_gram102_left := by decide +kernel

private def box226_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram102_run0 0 0 1 3 (102546091989290) true).map Grid.toRows)
private def box226_gram102_right : Option (Grid 12) := box226_gram102_rightRows.map Grid.ofRows
private theorem box226_gram102_right_eq : splitChild? (encodedSigns sides) box226_gram102_run0 0 0 1 3 (102546091989290) true = box226_gram102_right := by decide +kernel

private def box226_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram102_left.bind (run (encodedSigns sides) 32 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a0437062763164314031a7507350754043a673a49083a1638053a043645143516531503140316310))).map Grid.toRows)
private def box226_gram103_run0 : Option (Grid 12) := box226_gram103_run0Rows.map Grid.ofRows
private theorem box226_gram103_run0_eq : (box226_gram102_left.bind (run (encodedSigns sides) 32 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a0437062763164314031a7507350754043a673a49083a1638053a043645143516531503140316310)) = box226_gram103_run0 := by decide +kernel

private def box226_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram103_run0.bind (run (encodedSigns sides) 4 0x7431437031707130))).map Grid.toRows)
private def box226_gram103_run32 : Option (Grid 12) := box226_gram103_run32Rows.map Grid.ofRows
private theorem box226_gram103_run32_eq : (box226_gram103_run0.bind (run (encodedSigns sides) 4 0x7431437031707130)) = box226_gram103_run32 := by decide +kernel

private theorem box226_gram103_run : box226_gram102_left.bind (run (encodedSigns sides) 36 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a0437062763164314031a7507350754043a673a49083a1638053a043645143516531503140316310) = box226_gram103_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a0437062763164314031a7507350754043a673a49083a1638053a043645143516531503140316310 box226_gram103_run0_eq (box226_gram103_run32_eq)

def box226_gram103 : Tree 12 := .close 36 0x743143703170713073a470a4715470627631403175907540731043a673a471a4a0437062763164314031a7507350754043a673a49083a1638053a043645143516531503140316310
private theorem box226_gram103_checked : box226_gram103.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram102_left = true :=
  Tree.checkToFrom_close_eq box226_gram103_run (by decide +kernel)

private def box226_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram102_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box226_gram104_run0 : Option (Grid 12) := box226_gram104_run0Rows.map Grid.ofRows
private theorem box226_gram104_run0_eq : (box226_gram102_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box226_gram104_run0 := by decide +kernel

private theorem box226_gram104_run : box226_gram102_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box226_gram104_run0 :=
  box226_gram104_run0_eq

def box226_gram104 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box226_gram104_checked : box226_gram104.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram102_right = true :=
  Tree.checkToFrom_close_eq box226_gram104_run (by decide +kernel)

def box226_gram102 : Tree 12 := .split 7 0xa75043a6a0535061645175906583 1 3 (102546091989290) box226_gram103 box226_gram104
private theorem box226_gram102_checked : box226_gram102.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram98_right = true :=
  Tree.checkToFrom_split_eq box226_gram102_run box226_gram102_left_eq box226_gram102_right_eq box226_gram103_checked box226_gram104_checked

def box226_gram98 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81837871747146) box226_gram99 box226_gram102
private theorem box226_gram98_checked : box226_gram98.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram90_right = true :=
  Tree.checkToFrom_split_eq box226_gram98_run box226_gram98_left_eq box226_gram98_right_eq box226_gram99_checked box226_gram102_checked

def box226_gram90 : Tree 12 := .split 1 0x9853 1 3 (91976930465782) box226_gram91 box226_gram98
theorem box226_gram90_checked : box226_gram90.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram78_right = true :=
  Tree.checkToFrom_split_eq box226_gram90_run box226_gram90_left_eq box226_gram90_right_eq box226_gram91_checked box226_gram98_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

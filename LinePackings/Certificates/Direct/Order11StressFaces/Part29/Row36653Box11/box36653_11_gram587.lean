module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram587_run : box36653_11_gram545_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram545_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram545_right

private def box36653_11_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram545_right 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram587_left : Option (Grid 11) := box36653_11_gram587_leftRows.map Grid.ofRows
private theorem box36653_11_gram587_left_eq : splitChild? row36653Orientation.signs box36653_11_gram545_right 0 0 0 5 (174423483979417) false = box36653_11_gram587_left := by decide +kernel

private def box36653_11_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram545_right 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram587_right : Option (Grid 11) := box36653_11_gram587_rightRows.map Grid.ofRows
private theorem box36653_11_gram587_right_eq : splitChild? row36653Orientation.signs box36653_11_gram545_right 0 0 0 5 (174423483979417) true = box36653_11_gram587_right := by decide +kernel

private def box36653_11_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram587_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram588_run0 : Option (Grid 11) := box36653_11_gram588_run0Rows.map Grid.ofRows
private theorem box36653_11_gram588_run0_eq : (box36653_11_gram587_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram588_run0 := by decide +kernel

private theorem box36653_11_gram588_run : box36653_11_gram587_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram588_run0 :=
  box36653_11_gram588_run0_eq

private def box36653_11_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram588_run0 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram588_left : Option (Grid 11) := box36653_11_gram588_leftRows.map Grid.ofRows
private theorem box36653_11_gram588_left_eq : splitChild? row36653Orientation.signs box36653_11_gram588_run0 0 0 5 8 (-24707699522149) false = box36653_11_gram588_left := by decide +kernel

private def box36653_11_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram588_run0 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram588_right : Option (Grid 11) := box36653_11_gram588_rightRows.map Grid.ofRows
private theorem box36653_11_gram588_right_eq : splitChild? row36653Orientation.signs box36653_11_gram588_run0 0 0 5 8 (-24707699522149) true = box36653_11_gram588_right := by decide +kernel

private theorem box36653_11_gram589_run : box36653_11_gram588_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram588_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram588_left

private def box36653_11_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram588_left 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram589_left : Option (Grid 11) := box36653_11_gram589_leftRows.map Grid.ofRows
private theorem box36653_11_gram589_left_eq : splitChild? row36653Orientation.signs box36653_11_gram588_left 0 0 0 8 (124518222493661) false = box36653_11_gram589_left := by decide +kernel

private def box36653_11_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram588_left 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram589_right : Option (Grid 11) := box36653_11_gram589_rightRows.map Grid.ofRows
private theorem box36653_11_gram589_right_eq : splitChild? row36653Orientation.signs box36653_11_gram588_left 0 0 0 8 (124518222493661) true = box36653_11_gram589_right := by decide +kernel

private def box36653_11_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram589_left.bind (run row36653Orientation.signs 8 0x53a8a384438553805310421053a8a384438031808150))).map Grid.toRows)
private def box36653_11_gram590_run0 : Option (Grid 11) := box36653_11_gram590_run0Rows.map Grid.ofRows
private theorem box36653_11_gram590_run0_eq : (box36653_11_gram589_left.bind (run row36653Orientation.signs 8 0x53a8a384438553805310421053a8a384438031808150)) = box36653_11_gram590_run0 := by decide +kernel

private def box36653_11_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram590_run0.bind (run row36653Orientation.signs 3 0x53a8a3844385))).map Grid.toRows)
private def box36653_11_gram590_run8 : Option (Grid 11) := box36653_11_gram590_run8Rows.map Grid.ofRows
private theorem box36653_11_gram590_run8_eq : (box36653_11_gram590_run0.bind (run row36653Orientation.signs 3 0x53a8a3844385)) = box36653_11_gram590_run8 := by decide +kernel

private theorem box36653_11_gram590_run : box36653_11_gram589_left.bind (run row36653Orientation.signs 11 0x53a8a384438553805310421053a8a384438031808150) = box36653_11_gram590_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a384438553805310421053a8a384438031808150 box36653_11_gram590_run0_eq (box36653_11_gram590_run8_eq)

private def box36653_11_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram590_run8 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram590_left : Option (Grid 11) := box36653_11_gram590_leftRows.map Grid.ofRows
private theorem box36653_11_gram590_left_eq : splitChild? row36653Orientation.signs box36653_11_gram590_run8 0 0 0 5 (161947168607978) false = box36653_11_gram590_left := by decide +kernel

private def box36653_11_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram590_run8 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram590_right : Option (Grid 11) := box36653_11_gram590_rightRows.map Grid.ofRows
private theorem box36653_11_gram590_right_eq : splitChild? row36653Orientation.signs box36653_11_gram590_run8 0 0 0 5 (161947168607978) true = box36653_11_gram590_right := by decide +kernel

private def box36653_11_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram590_left.bind (run row36653Orientation.signs 8 0x40324251405132413240542032104286645365824051548082502150))).map Grid.toRows)
private def box36653_11_gram591_run0 : Option (Grid 11) := box36653_11_gram591_run0Rows.map Grid.ofRows
private theorem box36653_11_gram591_run0_eq : (box36653_11_gram590_left.bind (run row36653Orientation.signs 8 0x40324251405132413240542032104286645365824051548082502150)) = box36653_11_gram591_run0 := by decide +kernel

private def box36653_11_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram591_run0.bind (run row36653Orientation.signs 6 0x403242514051324132405420))).map Grid.toRows)
private def box36653_11_gram591_run8 : Option (Grid 11) := box36653_11_gram591_run8Rows.map Grid.ofRows
private theorem box36653_11_gram591_run8_eq : (box36653_11_gram591_run0.bind (run row36653Orientation.signs 6 0x403242514051324132405420)) = box36653_11_gram591_run8 := by decide +kernel

private theorem box36653_11_gram591_run : box36653_11_gram590_left.bind (run row36653Orientation.signs 14 0x40324251405132413240542032104286645365824051548082502150) = box36653_11_gram591_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40324251405132413240542032104286645365824051548082502150 box36653_11_gram591_run0_eq (box36653_11_gram591_run8_eq)

def box36653_11_gram591 : Tree 11 := .close 14 0x40324251405132413240542032104286645365824051548082502150
private theorem box36653_11_gram591_checked : box36653_11_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram590_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram591_run (by decide +kernel)

private def box36653_11_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram590_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241542032104286645365824081423153803180825081502150))).map Grid.toRows)
private def box36653_11_gram592_run0 : Option (Grid 11) := box36653_11_gram592_run0Rows.map Grid.ofRows
private theorem box36653_11_gram592_run0_eq : (box36653_11_gram590_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241542032104286645365824081423153803180825081502150)) = box36653_11_gram592_run0 := by decide +kernel

private def box36653_11_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram592_run0.bind (run row36653Orientation.signs 8 0x432143803240428664536582405182415420321042866453))).map Grid.toRows)
private def box36653_11_gram592_run8 : Option (Grid 11) := box36653_11_gram592_run8Rows.map Grid.ofRows
private theorem box36653_11_gram592_run8_eq : (box36653_11_gram592_run0.bind (run row36653Orientation.signs 8 0x432143803240428664536582405182415420321042866453)) = box36653_11_gram592_run8 := by decide +kernel

private def box36653_11_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram592_run8.bind (run row36653Orientation.signs 4 0x4321438032404286))).map Grid.toRows)
private def box36653_11_gram592_run16 : Option (Grid 11) := box36653_11_gram592_run16Rows.map Grid.ofRows
private theorem box36653_11_gram592_run16_eq : (box36653_11_gram592_run8.bind (run row36653Orientation.signs 4 0x4321438032404286)) = box36653_11_gram592_run16 := by decide +kernel

private theorem box36653_11_gram592_run : box36653_11_gram590_right.bind (run row36653Orientation.signs 20 0x43214380324042866453658240518241542032104286645365824081423153803180825081502150) = box36653_11_gram592_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x43214380324042866453658240518241542032104286645365824081423153803180825081502150 box36653_11_gram592_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x432143803240428664536582405182415420321042866453 box36653_11_gram592_run8_eq (box36653_11_gram592_run16_eq))

def box36653_11_gram592 : Tree 11 := .close 20 0x43214380324042866453658240518241542032104286645365824081423153803180825081502150
private theorem box36653_11_gram592_checked : box36653_11_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram590_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram592_run (by decide +kernel)

def box36653_11_gram590 : Tree 11 := .split 11 0x53a8a384438553805310421053a8a384438031808150 0 5 (161947168607978) box36653_11_gram591 box36653_11_gram592
private theorem box36653_11_gram590_checked : box36653_11_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram589_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram590_run box36653_11_gram590_left_eq box36653_11_gram590_right_eq box36653_11_gram591_checked box36653_11_gram592_checked

private def box36653_11_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram589_right.bind (run row36653Orientation.signs 8 0x53a8a384438053106083408331808150))).map Grid.toRows)
private def box36653_11_gram593_run0 : Option (Grid 11) := box36653_11_gram593_run0Rows.map Grid.ofRows
private theorem box36653_11_gram593_run0_eq : (box36653_11_gram589_right.bind (run row36653Orientation.signs 8 0x53a8a384438053106083408331808150)) = box36653_11_gram593_run0 := by decide +kernel

private theorem box36653_11_gram593_run : box36653_11_gram589_right.bind (run row36653Orientation.signs 8 0x53a8a384438053106083408331808150) = box36653_11_gram593_run0 :=
  box36653_11_gram593_run0_eq

private def box36653_11_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram593_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram593_left : Option (Grid 11) := box36653_11_gram593_leftRows.map Grid.ofRows
private theorem box36653_11_gram593_left_eq : splitChild? row36653Orientation.signs box36653_11_gram593_run0 0 0 0 5 (161947168607978) false = box36653_11_gram593_left := by decide +kernel

private def box36653_11_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram593_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram593_right : Option (Grid 11) := box36653_11_gram593_rightRows.map Grid.ofRows
private theorem box36653_11_gram593_right_eq : splitChild? row36653Orientation.signs box36653_11_gram593_run0 0 0 0 5 (161947168607978) true = box36653_11_gram593_right := by decide +kernel

private def box36653_11_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram593_left.bind (run row36653Orientation.signs 8 0x4032405132414321318032404286438554636453658282415410421042866453658240815380825081502150))).map Grid.toRows)
private def box36653_11_gram594_run0 : Option (Grid 11) := box36653_11_gram594_run0Rows.map Grid.ofRows
private theorem box36653_11_gram594_run0_eq : (box36653_11_gram593_left.bind (run row36653Orientation.signs 8 0x4032405132414321318032404286438554636453658282415410421042866453658240815380825081502150)) = box36653_11_gram594_run0 := by decide +kernel

private def box36653_11_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram594_run0.bind (run row36653Orientation.signs 8 0x40324051324143213180324042864385546364536582824154104210))).map Grid.toRows)
private def box36653_11_gram594_run8 : Option (Grid 11) := box36653_11_gram594_run8Rows.map Grid.ofRows
private theorem box36653_11_gram594_run8_eq : (box36653_11_gram594_run0.bind (run row36653Orientation.signs 8 0x40324051324143213180324042864385546364536582824154104210)) = box36653_11_gram594_run8 := by decide +kernel

private def box36653_11_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram594_run8.bind (run row36653Orientation.signs 6 0x403240513241432131803240))).map Grid.toRows)
private def box36653_11_gram594_run16 : Option (Grid 11) := box36653_11_gram594_run16Rows.map Grid.ofRows
private theorem box36653_11_gram594_run16_eq : (box36653_11_gram594_run8.bind (run row36653Orientation.signs 6 0x403240513241432131803240)) = box36653_11_gram594_run16 := by decide +kernel

private theorem box36653_11_gram594_run : box36653_11_gram593_left.bind (run row36653Orientation.signs 22 0x4032405132414321318032404286438554636453658282415410421042866453658240815380825081502150) = box36653_11_gram594_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4032405132414321318032404286438554636453658282415410421042866453658240815380825081502150 box36653_11_gram594_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40324051324143213180324042864385546364536582824154104210 box36653_11_gram594_run8_eq (box36653_11_gram594_run16_eq))

def box36653_11_gram594 : Tree 11 := .close 22 0x4032405132414321318032404286438554636453658282415410421042866453658240815380825081502150
private theorem box36653_11_gram594_checked : box36653_11_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram593_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram594_run (by decide +kernel)

private def box36653_11_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram593_right.bind (run row36653Orientation.signs 8 0x403242514051324143214286546364536582824142104286643161203120438561846453658253808250815021505410))).map Grid.toRows)
private def box36653_11_gram595_run0 : Option (Grid 11) := box36653_11_gram595_run0Rows.map Grid.ofRows
private theorem box36653_11_gram595_run0_eq : (box36653_11_gram593_right.bind (run row36653Orientation.signs 8 0x403242514051324143214286546364536582824142104286643161203120438561846453658253808250815021505410)) = box36653_11_gram595_run0 := by decide +kernel

private def box36653_11_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram595_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432142865463645365828241421042866431612031204385))).map Grid.toRows)
private def box36653_11_gram595_run8 : Option (Grid 11) := box36653_11_gram595_run8Rows.map Grid.ofRows
private theorem box36653_11_gram595_run8_eq : (box36653_11_gram595_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432142865463645365828241421042866431612031204385)) = box36653_11_gram595_run8 := by decide +kernel

private def box36653_11_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram595_run8.bind (run row36653Orientation.signs 8 0x40324251405132414321428654636453))).map Grid.toRows)
private def box36653_11_gram595_run16 : Option (Grid 11) := box36653_11_gram595_run16Rows.map Grid.ofRows
private theorem box36653_11_gram595_run16_eq : (box36653_11_gram595_run8.bind (run row36653Orientation.signs 8 0x40324251405132414321428654636453)) = box36653_11_gram595_run16 := by decide +kernel

private theorem box36653_11_gram595_run : box36653_11_gram593_right.bind (run row36653Orientation.signs 24 0x403242514051324143214286546364536582824142104286643161203120438561846453658253808250815021505410) = box36653_11_gram595_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x403242514051324143214286546364536582824142104286643161203120438561846453658253808250815021505410 box36653_11_gram595_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4032425140513241432142865463645365828241421042866431612031204385 box36653_11_gram595_run8_eq (box36653_11_gram595_run16_eq))

def box36653_11_gram595 : Tree 11 := .close 24 0x403242514051324143214286546364536582824142104286643161203120438561846453658253808250815021505410
private theorem box36653_11_gram595_checked : box36653_11_gram595.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram593_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram595_run (by decide +kernel)

def box36653_11_gram593 : Tree 11 := .split 8 0x53a8a384438053106083408331808150 0 5 (161947168607978) box36653_11_gram594 box36653_11_gram595
private theorem box36653_11_gram593_checked : box36653_11_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram589_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram593_run box36653_11_gram593_left_eq box36653_11_gram593_right_eq box36653_11_gram594_checked box36653_11_gram595_checked

def box36653_11_gram589 : Tree 11 := .split 0 0x0 0 8 (124518222493661) box36653_11_gram590 box36653_11_gram593
private theorem box36653_11_gram589_checked : box36653_11_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram588_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram589_run box36653_11_gram589_left_eq box36653_11_gram589_right_eq box36653_11_gram590_checked box36653_11_gram593_checked

private def box36653_11_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram588_right.bind (run row36653Orientation.signs 8 0x406360524051548664856584645353406520531060434380405154a8))).map Grid.toRows)
private def box36653_11_gram596_run0 : Option (Grid 11) := box36653_11_gram596_run0Rows.map Grid.ofRows
private theorem box36653_11_gram596_run0_eq : (box36653_11_gram588_right.bind (run row36653Orientation.signs 8 0x406360524051548664856584645353406520531060434380405154a8)) = box36653_11_gram596_run0 := by decide +kernel

private def box36653_11_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram596_run0.bind (run row36653Orientation.signs 6 0x406360524051548664856584))).map Grid.toRows)
private def box36653_11_gram596_run8 : Option (Grid 11) := box36653_11_gram596_run8Rows.map Grid.ofRows
private theorem box36653_11_gram596_run8_eq : (box36653_11_gram596_run0.bind (run row36653Orientation.signs 6 0x406360524051548664856584)) = box36653_11_gram596_run8 := by decide +kernel

private theorem box36653_11_gram596_run : box36653_11_gram588_right.bind (run row36653Orientation.signs 14 0x406360524051548664856584645353406520531060434380405154a8) = box36653_11_gram596_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x406360524051548664856584645353406520531060434380405154a8 box36653_11_gram596_run0_eq (box36653_11_gram596_run8_eq)

def box36653_11_gram596 : Tree 11 := .close 14 0x406360524051548664856584645353406520531060434380405154a8
private theorem box36653_11_gram596_checked : box36653_11_gram596.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram588_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram596_run (by decide +kernel)

def box36653_11_gram588 : Tree 11 := .split 1 0x2150 5 8 (-24707699522149) box36653_11_gram589 box36653_11_gram596
private theorem box36653_11_gram588_checked : box36653_11_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram587_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram588_run box36653_11_gram588_left_eq box36653_11_gram588_right_eq box36653_11_gram589_checked box36653_11_gram596_checked

private def box36653_11_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram587_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram597_run0 : Option (Grid 11) := box36653_11_gram597_run0Rows.map Grid.ofRows
private theorem box36653_11_gram597_run0_eq : (box36653_11_gram587_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram597_run0 := by decide +kernel

private theorem box36653_11_gram597_run : box36653_11_gram587_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram597_run0 :=
  box36653_11_gram597_run0_eq

private def box36653_11_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram597_run0 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram597_left : Option (Grid 11) := box36653_11_gram597_leftRows.map Grid.ofRows
private theorem box36653_11_gram597_left_eq : splitChild? row36653Orientation.signs box36653_11_gram597_run0 0 0 5 8 (-24707699522149) false = box36653_11_gram597_left := by decide +kernel

private def box36653_11_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram597_run0 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram597_right : Option (Grid 11) := box36653_11_gram597_rightRows.map Grid.ofRows
private theorem box36653_11_gram597_right_eq : splitChild? row36653Orientation.signs box36653_11_gram597_run0 0 0 5 8 (-24707699522149) true = box36653_11_gram597_right := by decide +kernel

private theorem box36653_11_gram598_run : box36653_11_gram597_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram597_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram597_left

private def box36653_11_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram597_left 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram598_left : Option (Grid 11) := box36653_11_gram598_leftRows.map Grid.ofRows
private theorem box36653_11_gram598_left_eq : splitChild? row36653Orientation.signs box36653_11_gram597_left 0 0 0 8 (124518222493661) false = box36653_11_gram598_left := by decide +kernel

private def box36653_11_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram597_left 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram598_right : Option (Grid 11) := box36653_11_gram598_rightRows.map Grid.ofRows
private theorem box36653_11_gram598_right_eq : splitChild? row36653Orientation.signs box36653_11_gram597_left 0 0 0 8 (124518222493661) true = box36653_11_gram598_right := by decide +kernel

private def box36653_11_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram598_left.bind (run row36653Orientation.signs 4 0x4210531031808150))).map Grid.toRows)
private def box36653_11_gram599_run0 : Option (Grid 11) := box36653_11_gram599_run0Rows.map Grid.ofRows
private theorem box36653_11_gram599_run0_eq : (box36653_11_gram598_left.bind (run row36653Orientation.signs 4 0x4210531031808150)) = box36653_11_gram599_run0 := by decide +kernel

private theorem box36653_11_gram599_run : box36653_11_gram598_left.bind (run row36653Orientation.signs 4 0x4210531031808150) = box36653_11_gram599_run0 :=
  box36653_11_gram599_run0_eq

private def box36653_11_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram599_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram599_left : Option (Grid 11) := box36653_11_gram599_leftRows.map Grid.ofRows
private theorem box36653_11_gram599_left_eq : splitChild? row36653Orientation.signs box36653_11_gram599_run0 0 0 0 5 (186899799350856) false = box36653_11_gram599_left := by decide +kernel

private def box36653_11_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram599_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram599_right : Option (Grid 11) := box36653_11_gram599_rightRows.map Grid.ofRows
private theorem box36653_11_gram599_right_eq : splitChild? row36653Orientation.signs box36653_11_gram599_run0 0 0 0 5 (186899799350856) true = box36653_11_gram599_right := by decide +kernel

private def box36653_11_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram599_left.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram600_run0 : Option (Grid 11) := box36653_11_gram600_run0Rows.map Grid.ofRows
private theorem box36653_11_gram600_run0_eq : (box36653_11_gram599_left.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380a1856582408153803180825081502150)) = box36653_11_gram600_run0 := by decide +kernel

private def box36653_11_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram600_run0.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380))).map Grid.toRows)
private def box36653_11_gram600_run8 : Option (Grid 11) := box36653_11_gram600_run8Rows.map Grid.ofRows
private theorem box36653_11_gram600_run8_eq : (box36653_11_gram600_run0.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380)) = box36653_11_gram600_run8 := by decide +kernel

private def box36653_11_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram600_run8.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a2856453))).map Grid.toRows)
private def box36653_11_gram600_run16 : Option (Grid 11) := box36653_11_gram600_run16Rows.map Grid.ofRows
private theorem box36653_11_gram600_run16_eq : (box36653_11_gram600_run8.bind (run row36653Orientation.signs 8 0x403242a1425140513241a421324054864286328564536582a152a24182414286a2856453)) = box36653_11_gram600_run16 := by decide +kernel

private def box36653_11_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram600_run16.bind (run row36653Orientation.signs 8 0x403242a1425140513241a4213240548642863285))).map Grid.toRows)
private def box36653_11_gram600_run24 : Option (Grid 11) := box36653_11_gram600_run24Rows.map Grid.ofRows
private theorem box36653_11_gram600_run24_eq : (box36653_11_gram600_run16.bind (run row36653Orientation.signs 8 0x403242a1425140513241a4213240548642863285)) = box36653_11_gram600_run24 := by decide +kernel

private def box36653_11_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram600_run24.bind (run row36653Orientation.signs 2 0x403242a1))).map Grid.toRows)
private def box36653_11_gram600_run32 : Option (Grid 11) := box36653_11_gram600_run32Rows.map Grid.ofRows
private theorem box36653_11_gram600_run32_eq : (box36653_11_gram600_run24.bind (run row36653Orientation.signs 2 0x403242a1)) = box36653_11_gram600_run32 := by decide +kernel

private theorem box36653_11_gram600_run : box36653_11_gram599_left.bind (run row36653Orientation.signs 34 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380a1856582408153803180825081502150) = box36653_11_gram600_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380a1856582408153803180825081502150 box36653_11_gram600_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380 box36653_11_gram600_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x403242a1425140513241a421324054864286328564536582a152a24182414286a2856453 box36653_11_gram600_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x403242a1425140513241a4213240548642863285 box36653_11_gram600_run24_eq (box36653_11_gram600_run32_eq))))

def box36653_11_gram600 : Tree 11 := .close 34 0x403242a1425140513241a421324054864286328564536582a152a24182414286a28564536582824142866453423153a8a3844380a1856582408153803180825081502150
private theorem box36653_11_gram600_checked : box36653_11_gram600.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram599_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram600_run (by decide +kernel)

private def box36653_11_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram599_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram601_run0 : Option (Grid 11) := box36653_11_gram601_run0Rows.map Grid.ofRows
private theorem box36653_11_gram601_run0_eq : (box36653_11_gram599_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram601_run0 := by decide +kernel

private theorem box36653_11_gram601_run : box36653_11_gram599_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram601_run0 :=
  box36653_11_gram601_run0_eq

private def box36653_11_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram601_run0 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram601_left : Option (Grid 11) := box36653_11_gram601_leftRows.map Grid.ofRows
private theorem box36653_11_gram601_left_eq : splitChild? row36653Orientation.signs box36653_11_gram601_run0 0 0 0 8 (112041907122222) false = box36653_11_gram601_left := by decide +kernel

private def box36653_11_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram601_run0 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram601_right : Option (Grid 11) := box36653_11_gram601_rightRows.map Grid.ofRows
private theorem box36653_11_gram601_right_eq : splitChild? row36653Orientation.signs box36653_11_gram601_run0 0 0 0 8 (112041907122222) true = box36653_11_gram601_right := by decide +kernel

private def box36653_11_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram601_left.bind (run row36653Orientation.signs 8 0x403232414321438032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram602_run0 : Option (Grid 11) := box36653_11_gram602_run0Rows.map Grid.ofRows
private theorem box36653_11_gram602_run0_eq : (box36653_11_gram601_left.bind (run row36653Orientation.signs 8 0x403232414321438032104286645365824081423153804380318082508150)) = box36653_11_gram602_run0 := by decide +kernel

private def box36653_11_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram602_run0.bind (run row36653Orientation.signs 7 0x4032324143214380321042866453))).map Grid.toRows)
private def box36653_11_gram602_run8 : Option (Grid 11) := box36653_11_gram602_run8Rows.map Grid.ofRows
private theorem box36653_11_gram602_run8_eq : (box36653_11_gram602_run0.bind (run row36653Orientation.signs 7 0x4032324143214380321042866453)) = box36653_11_gram602_run8 := by decide +kernel

private theorem box36653_11_gram602_run : box36653_11_gram601_left.bind (run row36653Orientation.signs 15 0x403232414321438032104286645365824081423153804380318082508150) = box36653_11_gram602_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x403232414321438032104286645365824081423153804380318082508150 box36653_11_gram602_run0_eq (box36653_11_gram602_run8_eq)

def box36653_11_gram602 : Tree 11 := .close 15 0x403232414321438032104286645365824081423153804380318082508150
private theorem box36653_11_gram602_checked : box36653_11_gram602.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram601_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram602_run (by decide +kernel)

private def box36653_11_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram601_right.bind (run row36653Orientation.signs 8 0x853282413241432142864385645365825431423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram603_run0 : Option (Grid 11) := box36653_11_gram603_run0Rows.map Grid.ofRows
private theorem box36653_11_gram603_run0_eq : (box36653_11_gram601_right.bind (run row36653Orientation.signs 8 0x853282413241432142864385645365825431423153804380318082508150)) = box36653_11_gram603_run0 := by decide +kernel

private def box36653_11_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram603_run0.bind (run row36653Orientation.signs 7 0x8532824132414321428643856453))).map Grid.toRows)
private def box36653_11_gram603_run8 : Option (Grid 11) := box36653_11_gram603_run8Rows.map Grid.ofRows
private theorem box36653_11_gram603_run8_eq : (box36653_11_gram603_run0.bind (run row36653Orientation.signs 7 0x8532824132414321428643856453)) = box36653_11_gram603_run8 := by decide +kernel

private theorem box36653_11_gram603_run : box36653_11_gram601_right.bind (run row36653Orientation.signs 15 0x853282413241432142864385645365825431423153804380318082508150) = box36653_11_gram603_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x853282413241432142864385645365825431423153804380318082508150 box36653_11_gram603_run0_eq (box36653_11_gram603_run8_eq)

def box36653_11_gram603 : Tree 11 := .close 15 0x853282413241432142864385645365825431423153804380318082508150
private theorem box36653_11_gram603_checked : box36653_11_gram603.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram601_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram603_run (by decide +kernel)

def box36653_11_gram601 : Tree 11 := .split 1 0x2150 0 8 (112041907122222) box36653_11_gram602 box36653_11_gram603
private theorem box36653_11_gram601_checked : box36653_11_gram601.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram599_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram601_run box36653_11_gram601_left_eq box36653_11_gram601_right_eq box36653_11_gram602_checked box36653_11_gram603_checked

def box36653_11_gram599 : Tree 11 := .split 4 0x4210531031808150 0 5 (186899799350856) box36653_11_gram600 box36653_11_gram601
private theorem box36653_11_gram599_checked : box36653_11_gram599.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram598_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram599_run box36653_11_gram599_left_eq box36653_11_gram599_right_eq box36653_11_gram600_checked box36653_11_gram601_checked

private def box36653_11_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram598_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180))).map Grid.toRows)
private def box36653_11_gram604_run0 : Option (Grid 11) := box36653_11_gram604_run0Rows.map Grid.ofRows
private theorem box36653_11_gram604_run0_eq : (box36653_11_gram598_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180)) = box36653_11_gram604_run0 := by decide +kernel

private theorem box36653_11_gram604_run : box36653_11_gram598_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180) = box36653_11_gram604_run0 :=
  box36653_11_gram604_run0_eq

private def box36653_11_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram604_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram604_left : Option (Grid 11) := box36653_11_gram604_leftRows.map Grid.ofRows
private theorem box36653_11_gram604_left_eq : splitChild? row36653Orientation.signs box36653_11_gram604_run0 0 0 0 5 (186899799350856) false = box36653_11_gram604_left := by decide +kernel

private def box36653_11_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram604_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram604_right : Option (Grid 11) := box36653_11_gram604_rightRows.map Grid.ofRows
private theorem box36653_11_gram604_right_eq : splitChild? row36653Orientation.signs box36653_11_gram604_run0 0 0 0 5 (186899799350856) true = box36653_11_gram604_right := by decide +kernel

private def box36653_11_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram604_left.bind (run row36653Orientation.signs 8 0x53a8a3846184643161846431612031206184815021505310))).map Grid.toRows)
private def box36653_11_gram605_run0 : Option (Grid 11) := box36653_11_gram605_run0Rows.map Grid.ofRows
private theorem box36653_11_gram605_run0_eq : (box36653_11_gram604_left.bind (run row36653Orientation.signs 8 0x53a8a3846184643161846431612031206184815021505310)) = box36653_11_gram605_run0 := by decide +kernel

private def box36653_11_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram605_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846431))).map Grid.toRows)
private def box36653_11_gram605_run8 : Option (Grid 11) := box36653_11_gram605_run8Rows.map Grid.ofRows
private theorem box36653_11_gram605_run8_eq : (box36653_11_gram605_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846431)) = box36653_11_gram605_run8 := by decide +kernel

private theorem box36653_11_gram605_run : box36653_11_gram604_left.bind (run row36653Orientation.signs 12 0x53a8a3846184643161846431612031206184815021505310) = box36653_11_gram605_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3846184643161846431612031206184815021505310 box36653_11_gram605_run0_eq (box36653_11_gram605_run8_eq)

private def box36653_11_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram605_run8 0 0 0 8 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram605_left : Option (Grid 11) := box36653_11_gram605_leftRows.map Grid.ofRows
private theorem box36653_11_gram605_left_eq : splitChild? row36653Orientation.signs box36653_11_gram605_run8 0 0 0 8 (136994537865100) false = box36653_11_gram605_left := by decide +kernel

private def box36653_11_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram605_run8 0 0 0 8 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram605_right : Option (Grid 11) := box36653_11_gram605_rightRows.map Grid.ofRows
private theorem box36653_11_gram605_right_eq : splitChild? row36653Orientation.signs box36653_11_gram605_run8 0 0 0 8 (136994537865100) true = box36653_11_gram605_right := by decide +kernel

private def box36653_11_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram605_left.bind (run row36653Orientation.signs 8 0x403240513241543142314321542042864385408164315431423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram606_run0 : Option (Grid 11) := box36653_11_gram606_run0Rows.map Grid.ofRows
private theorem box36653_11_gram606_run0_eq : (box36653_11_gram605_left.bind (run row36653Orientation.signs 8 0x403240513241543142314321542042864385408164315431423153804380318082508150)) = box36653_11_gram606_run0 := by decide +kernel

private def box36653_11_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram606_run0.bind (run row36653Orientation.signs 8 0x4032405132415431423143215420428643854081))).map Grid.toRows)
private def box36653_11_gram606_run8 : Option (Grid 11) := box36653_11_gram606_run8Rows.map Grid.ofRows
private theorem box36653_11_gram606_run8_eq : (box36653_11_gram606_run0.bind (run row36653Orientation.signs 8 0x4032405132415431423143215420428643854081)) = box36653_11_gram606_run8 := by decide +kernel

private def box36653_11_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram606_run8.bind (run row36653Orientation.signs 2 0x40324051))).map Grid.toRows)
private def box36653_11_gram606_run16 : Option (Grid 11) := box36653_11_gram606_run16Rows.map Grid.ofRows
private theorem box36653_11_gram606_run16_eq : (box36653_11_gram606_run8.bind (run row36653Orientation.signs 2 0x40324051)) = box36653_11_gram606_run16 := by decide +kernel

private theorem box36653_11_gram606_run : box36653_11_gram605_left.bind (run row36653Orientation.signs 18 0x403240513241543142314321542042864385408164315431423153804380318082508150) = box36653_11_gram606_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x403240513241543142314321542042864385408164315431423153804380318082508150 box36653_11_gram606_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4032405132415431423143215420428643854081 box36653_11_gram606_run8_eq (box36653_11_gram606_run16_eq))

def box36653_11_gram606 : Tree 11 := .close 18 0x403240513241543142314321542042864385408164315431423153804380318082508150
private theorem box36653_11_gram606_checked : box36653_11_gram606.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram605_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram606_run (by decide +kernel)

private def box36653_11_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram605_right.bind (run row36653Orientation.signs 8 0x8143814231423241423143213260428643856431543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram607_run0 : Option (Grid 11) := box36653_11_gram607_run0Rows.map Grid.ofRows
private theorem box36653_11_gram607_run0_eq : (box36653_11_gram605_right.bind (run row36653Orientation.signs 8 0x8143814231423241423143213260428643856431543153804380318082508150)) = box36653_11_gram607_run0 := by decide +kernel

private def box36653_11_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram607_run0.bind (run row36653Orientation.signs 8 0x81438142314232414231432132604286))).map Grid.toRows)
private def box36653_11_gram607_run8 : Option (Grid 11) := box36653_11_gram607_run8Rows.map Grid.ofRows
private theorem box36653_11_gram607_run8_eq : (box36653_11_gram607_run0.bind (run row36653Orientation.signs 8 0x81438142314232414231432132604286)) = box36653_11_gram607_run8 := by decide +kernel

private theorem box36653_11_gram607_run : box36653_11_gram605_right.bind (run row36653Orientation.signs 16 0x8143814231423241423143213260428643856431543153804380318082508150) = box36653_11_gram607_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8143814231423241423143213260428643856431543153804380318082508150 box36653_11_gram607_run0_eq (box36653_11_gram607_run8_eq)

def box36653_11_gram607 : Tree 11 := .close 16 0x8143814231423241423143213260428643856431543153804380318082508150
private theorem box36653_11_gram607_checked : box36653_11_gram607.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram605_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram607_run (by decide +kernel)

def box36653_11_gram605 : Tree 11 := .split 12 0x53a8a3846184643161846431612031206184815021505310 0 8 (136994537865100) box36653_11_gram606 box36653_11_gram607
private theorem box36653_11_gram605_checked : box36653_11_gram605.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram604_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram605_run box36653_11_gram605_left_eq box36653_11_gram605_right_eq box36653_11_gram606_checked box36653_11_gram607_checked

private def box36653_11_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram604_right.bind (run row36653Orientation.signs 8 0x618440516431612031205410321061846582825081502150))).map Grid.toRows)
private def box36653_11_gram608_run0 : Option (Grid 11) := box36653_11_gram608_run0Rows.map Grid.ofRows
private theorem box36653_11_gram608_run0_eq : (box36653_11_gram604_right.bind (run row36653Orientation.signs 8 0x618440516431612031205410321061846582825081502150)) = box36653_11_gram608_run0 := by decide +kernel

private def box36653_11_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram608_run0.bind (run row36653Orientation.signs 4 0x6184405164316120))).map Grid.toRows)
private def box36653_11_gram608_run8 : Option (Grid 11) := box36653_11_gram608_run8Rows.map Grid.ofRows
private theorem box36653_11_gram608_run8_eq : (box36653_11_gram608_run0.bind (run row36653Orientation.signs 4 0x6184405164316120)) = box36653_11_gram608_run8 := by decide +kernel

private theorem box36653_11_gram608_run : box36653_11_gram604_right.bind (run row36653Orientation.signs 12 0x618440516431612031205410321061846582825081502150) = box36653_11_gram608_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x618440516431612031205410321061846582825081502150 box36653_11_gram608_run0_eq (box36653_11_gram608_run8_eq)

private def box36653_11_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram608_run8 0 0 0 8 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram608_left : Option (Grid 11) := box36653_11_gram608_leftRows.map Grid.ofRows
private theorem box36653_11_gram608_left_eq : splitChild? row36653Orientation.signs box36653_11_gram608_run8 0 0 0 8 (136994537865100) false = box36653_11_gram608_left := by decide +kernel

private def box36653_11_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram608_run8 0 0 0 8 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram608_right : Option (Grid 11) := box36653_11_gram608_rightRows.map Grid.ofRows
private theorem box36653_11_gram608_right_eq : splitChild? row36653Orientation.signs box36653_11_gram608_run8 0 0 0 8 (136994537865100) true = box36653_11_gram608_right := by decide +kernel

private def box36653_11_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram608_left.bind (run row36653Orientation.signs 8 0x856282414286658464536543658254314231538043803180825081505320))).map Grid.toRows)
private def box36653_11_gram609_run0 : Option (Grid 11) := box36653_11_gram609_run0Rows.map Grid.ofRows
private theorem box36653_11_gram609_run0_eq : (box36653_11_gram608_left.bind (run row36653Orientation.signs 8 0x856282414286658464536543658254314231538043803180825081505320)) = box36653_11_gram609_run0 := by decide +kernel

private def box36653_11_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram609_run0.bind (run row36653Orientation.signs 7 0x8562824142866584645365436582))).map Grid.toRows)
private def box36653_11_gram609_run8 : Option (Grid 11) := box36653_11_gram609_run8Rows.map Grid.ofRows
private theorem box36653_11_gram609_run8_eq : (box36653_11_gram609_run0.bind (run row36653Orientation.signs 7 0x8562824142866584645365436582)) = box36653_11_gram609_run8 := by decide +kernel

private theorem box36653_11_gram609_run : box36653_11_gram608_left.bind (run row36653Orientation.signs 15 0x856282414286658464536543658254314231538043803180825081505320) = box36653_11_gram609_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x856282414286658464536543658254314231538043803180825081505320 box36653_11_gram609_run0_eq (box36653_11_gram609_run8_eq)

def box36653_11_gram609 : Tree 11 := .close 15 0x856282414286658464536543658254314231538043803180825081505320
private theorem box36653_11_gram609_checked : box36653_11_gram609.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram608_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram609_run (by decide +kernel)

private def box36653_11_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram608_right.bind (run row36653Orientation.signs 8 0x61206143316260526132326143803260652061206584408361436052405164315431658053804380318081505320))).map Grid.toRows)
private def box36653_11_gram610_run0 : Option (Grid 11) := box36653_11_gram610_run0Rows.map Grid.ofRows
private theorem box36653_11_gram610_run0_eq : (box36653_11_gram608_right.bind (run row36653Orientation.signs 8 0x61206143316260526132326143803260652061206584408361436052405164315431658053804380318081505320)) = box36653_11_gram610_run0 := by decide +kernel

private def box36653_11_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram610_run0.bind (run row36653Orientation.signs 8 0x612061433162605261323261438032606520612065844083614360524051))).map Grid.toRows)
private def box36653_11_gram610_run8 : Option (Grid 11) := box36653_11_gram610_run8Rows.map Grid.ofRows
private theorem box36653_11_gram610_run8_eq : (box36653_11_gram610_run0.bind (run row36653Orientation.signs 8 0x612061433162605261323261438032606520612065844083614360524051)) = box36653_11_gram610_run8 := by decide +kernel

private def box36653_11_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram610_run8.bind (run row36653Orientation.signs 7 0x6120614331626052613232614380))).map Grid.toRows)
private def box36653_11_gram610_run16 : Option (Grid 11) := box36653_11_gram610_run16Rows.map Grid.ofRows
private theorem box36653_11_gram610_run16_eq : (box36653_11_gram610_run8.bind (run row36653Orientation.signs 7 0x6120614331626052613232614380)) = box36653_11_gram610_run16 := by decide +kernel

private theorem box36653_11_gram610_run : box36653_11_gram608_right.bind (run row36653Orientation.signs 23 0x61206143316260526132326143803260652061206584408361436052405164315431658053804380318081505320) = box36653_11_gram610_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x61206143316260526132326143803260652061206584408361436052405164315431658053804380318081505320 box36653_11_gram610_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x612061433162605261323261438032606520612065844083614360524051 box36653_11_gram610_run8_eq (box36653_11_gram610_run16_eq))

def box36653_11_gram610 : Tree 11 := .close 23 0x61206143316260526132326143803260652061206584408361436052405164315431658053804380318081505320
private theorem box36653_11_gram610_checked : box36653_11_gram610.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram608_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram610_run (by decide +kernel)

def box36653_11_gram608 : Tree 11 := .split 12 0x618440516431612031205410321061846582825081502150 0 8 (136994537865100) box36653_11_gram609 box36653_11_gram610
private theorem box36653_11_gram608_checked : box36653_11_gram608.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram604_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram608_run box36653_11_gram608_left_eq box36653_11_gram608_right_eq box36653_11_gram609_checked box36653_11_gram610_checked

def box36653_11_gram604 : Tree 11 := .split 8 0x81303120648343804210608340833180 0 5 (186899799350856) box36653_11_gram605 box36653_11_gram608
private theorem box36653_11_gram604_checked : box36653_11_gram604.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram598_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram604_run box36653_11_gram604_left_eq box36653_11_gram604_right_eq box36653_11_gram605_checked box36653_11_gram608_checked

def box36653_11_gram598 : Tree 11 := .split 0 0x0 0 8 (124518222493661) box36653_11_gram599 box36653_11_gram604
private theorem box36653_11_gram598_checked : box36653_11_gram598.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram597_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram598_run box36653_11_gram598_left_eq box36653_11_gram598_right_eq box36653_11_gram599_checked box36653_11_gram604_checked

private def box36653_11_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram597_right.bind (run row36653Orientation.signs 8 0x54104063605240515486658464535380534065205310604343803140405154a8))).map Grid.toRows)
private def box36653_11_gram611_run0 : Option (Grid 11) := box36653_11_gram611_run0Rows.map Grid.ofRows
private theorem box36653_11_gram611_run0_eq : (box36653_11_gram597_right.bind (run row36653Orientation.signs 8 0x54104063605240515486658464535380534065205310604343803140405154a8)) = box36653_11_gram611_run0 := by decide +kernel

private def box36653_11_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram611_run0.bind (run row36653Orientation.signs 8 0x54104063605240515486658464535380))).map Grid.toRows)
private def box36653_11_gram611_run8 : Option (Grid 11) := box36653_11_gram611_run8Rows.map Grid.ofRows
private theorem box36653_11_gram611_run8_eq : (box36653_11_gram611_run0.bind (run row36653Orientation.signs 8 0x54104063605240515486658464535380)) = box36653_11_gram611_run8 := by decide +kernel

private theorem box36653_11_gram611_run : box36653_11_gram597_right.bind (run row36653Orientation.signs 16 0x54104063605240515486658464535380534065205310604343803140405154a8) = box36653_11_gram611_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x54104063605240515486658464535380534065205310604343803140405154a8 box36653_11_gram611_run0_eq (box36653_11_gram611_run8_eq)

def box36653_11_gram611 : Tree 11 := .close 16 0x54104063605240515486658464535380534065205310604343803140405154a8
private theorem box36653_11_gram611_checked : box36653_11_gram611.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram597_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram611_run (by decide +kernel)

def box36653_11_gram597 : Tree 11 := .split 1 0x2150 5 8 (-24707699522149) box36653_11_gram598 box36653_11_gram611
private theorem box36653_11_gram597_checked : box36653_11_gram597.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram587_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram597_run box36653_11_gram597_left_eq box36653_11_gram597_right_eq box36653_11_gram598_checked box36653_11_gram611_checked

def box36653_11_gram587 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram588 box36653_11_gram597
theorem box36653_11_gram587_checked : box36653_11_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram545_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram587_run box36653_11_gram587_left_eq box36653_11_gram587_right_eq box36653_11_gram588_checked box36653_11_gram597_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

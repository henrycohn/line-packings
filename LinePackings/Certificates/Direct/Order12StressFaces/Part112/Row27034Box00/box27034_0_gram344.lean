module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_0_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram280_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_0_gram344_run0 : Option (Grid 12) := box27034_0_gram344_run0Rows.map Grid.ofRows
private theorem box27034_0_gram344_run0_eq : (box27034_0_gram280_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram344_run0 := by decide +kernel

private theorem box27034_0_gram344_run : box27034_0_gram280_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram344_run0 :=
  box27034_0_gram344_run0_eq

private def box27034_0_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram344_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box27034_0_gram344_left : Option (Grid 12) := box27034_0_gram344_leftRows.map Grid.ofRows
private theorem box27034_0_gram344_left_eq : splitChild? row27034Orientation.signs box27034_0_gram344_run0 0 0 4 6 (-108883598559678) false = box27034_0_gram344_left := by decide +kernel

private def box27034_0_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram344_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box27034_0_gram344_right : Option (Grid 12) := box27034_0_gram344_rightRows.map Grid.ofRows
private theorem box27034_0_gram344_right_eq : splitChild? row27034Orientation.signs box27034_0_gram344_run0 0 0 4 6 (-108883598559678) true = box27034_0_gram344_right := by decide +kernel

private def box27034_0_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram344_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_0_gram345_run0 : Option (Grid 12) := box27034_0_gram345_run0Rows.map Grid.ofRows
private theorem box27034_0_gram345_run0_eq : (box27034_0_gram344_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_0_gram345_run0 := by decide +kernel

private theorem box27034_0_gram345_run : box27034_0_gram344_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_0_gram345_run0 :=
  box27034_0_gram345_run0_eq

private def box27034_0_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram345_run0 0 0 0 11 (156273863400988) false).map Grid.toRows)
private def box27034_0_gram345_left : Option (Grid 12) := box27034_0_gram345_leftRows.map Grid.ofRows
private theorem box27034_0_gram345_left_eq : splitChild? row27034Orientation.signs box27034_0_gram345_run0 0 0 0 11 (156273863400988) false = box27034_0_gram345_left := by decide +kernel

private def box27034_0_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram345_run0 0 0 0 11 (156273863400988) true).map Grid.toRows)
private def box27034_0_gram345_right : Option (Grid 12) := box27034_0_gram345_rightRows.map Grid.ofRows
private theorem box27034_0_gram345_right_eq : splitChild? row27034Orientation.signs box27034_0_gram345_run0 0 0 0 11 (156273863400988) true = box27034_0_gram345_right := by decide +kernel

private theorem box27034_0_gram346_run : box27034_0_gram345_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram345_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram345_left

private def box27034_0_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram345_left 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram346_left : Option (Grid 12) := box27034_0_gram346_leftRows.map Grid.ofRows
private theorem box27034_0_gram346_left_eq : splitChild? row27034Orientation.signs box27034_0_gram345_left 0 0 0 6 (156520458802562) false = box27034_0_gram346_left := by decide +kernel

private def box27034_0_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram345_left 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram346_right : Option (Grid 12) := box27034_0_gram346_rightRows.map Grid.ofRows
private theorem box27034_0_gram346_right_eq : splitChild? row27034Orientation.signs box27034_0_gram345_left 0 0 0 6 (156520458802562) true = box27034_0_gram346_right := by decide +kernel

private theorem box27034_0_gram347_run : box27034_0_gram346_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram346_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram346_left

private def box27034_0_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram346_left 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram347_left : Option (Grid 12) := box27034_0_gram347_leftRows.map Grid.ofRows
private theorem box27034_0_gram347_left_eq : splitChild? row27034Orientation.signs box27034_0_gram346_left 0 0 4 6 (-156520458802562) false = box27034_0_gram347_left := by decide +kernel

private def box27034_0_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram346_left 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram347_right : Option (Grid 12) := box27034_0_gram347_rightRows.map Grid.ofRows
private theorem box27034_0_gram347_right_eq : splitChild? row27034Orientation.signs box27034_0_gram346_left 0 0 4 6 (-156520458802562) true = box27034_0_gram347_right := by decide +kernel

private def box27034_0_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram347_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_0_gram348_run0 : Option (Grid 12) := box27034_0_gram348_run0Rows.map Grid.ofRows
private theorem box27034_0_gram348_run0_eq : (box27034_0_gram347_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_0_gram348_run0 := by decide +kernel

private theorem box27034_0_gram348_run : box27034_0_gram347_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_0_gram348_run0 :=
  box27034_0_gram348_run0_eq

private def box27034_0_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram348_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram348_left : Option (Grid 12) := box27034_0_gram348_leftRows.map Grid.ofRows
private theorem box27034_0_gram348_left_eq : splitChild? row27034Orientation.signs box27034_0_gram348_run0 0 0 0 11 (132332135578759) false = box27034_0_gram348_left := by decide +kernel

private def box27034_0_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram348_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram348_right : Option (Grid 12) := box27034_0_gram348_rightRows.map Grid.ofRows
private theorem box27034_0_gram348_right_eq : splitChild? row27034Orientation.signs box27034_0_gram348_run0 0 0 0 11 (132332135578759) true = box27034_0_gram348_right := by decide +kernel

private def box27034_0_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram348_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_0_gram349_run0 : Option (Grid 12) := box27034_0_gram349_run0Rows.map Grid.ofRows
private theorem box27034_0_gram349_run0_eq : (box27034_0_gram348_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_0_gram349_run0 := by decide +kernel

private theorem box27034_0_gram349_run : box27034_0_gram348_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_0_gram349_run0 :=
  box27034_0_gram349_run0_eq

private def box27034_0_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram349_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram349_left : Option (Grid 12) := box27034_0_gram349_leftRows.map Grid.ofRows
private theorem box27034_0_gram349_left_eq : splitChild? row27034Orientation.signs box27034_0_gram349_run0 0 0 0 6 (132702028681120) false = box27034_0_gram349_left := by decide +kernel

private def box27034_0_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram349_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram349_right : Option (Grid 12) := box27034_0_gram349_rightRows.map Grid.ofRows
private theorem box27034_0_gram349_right_eq : splitChild? row27034Orientation.signs box27034_0_gram349_run0 0 0 0 6 (132702028681120) true = box27034_0_gram349_right := by decide +kernel

private def box27034_0_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram349_left.bind (run row27034Orientation.signs 29 0x429692b492b3b963423163402140b42064203210429692b3b96342602140b410b3103210429692b3b963423121b0b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_0_gram350_run0 : Option (Grid 12) := box27034_0_gram350_run0Rows.map Grid.ofRows
private theorem box27034_0_gram350_run0_eq : (box27034_0_gram349_left.bind (run row27034Orientation.signs 29 0x429692b492b3b963423163402140b42064203210429692b3b96342602140b410b3103210429692b3b963423121b0b1203210936421b0b2606340)) = box27034_0_gram350_run0 := by decide +kernel

private theorem box27034_0_gram350_run : box27034_0_gram349_left.bind (run row27034Orientation.signs 29 0x429692b492b3b963423163402140b42064203210429692b3b96342602140b410b3103210429692b3b963423121b0b1203210936421b0b2606340) = box27034_0_gram350_run0 :=
  box27034_0_gram350_run0_eq

def box27034_0_gram350 : Tree 12 := .close 29 0x429692b492b3b963423163402140b42064203210429692b3b96342602140b410b3103210429692b3b963423121b0b1203210936421b0b2606340
private theorem box27034_0_gram350_checked : box27034_0_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram349_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram350_run (by decide +kernel)

private def box27034_0_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram349_right.bind (run row27034Orientation.signs 19 0x42303210429692b4b963324142312140b410b310429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_0_gram351_run0 : Option (Grid 12) := box27034_0_gram351_run0Rows.map Grid.ofRows
private theorem box27034_0_gram351_run0_eq : (box27034_0_gram349_right.bind (run row27034Orientation.signs 19 0x42303210429692b4b963324142312140b410b310429692b3b963423121b0b260b16063406120)) = box27034_0_gram351_run0 := by decide +kernel

private theorem box27034_0_gram351_run : box27034_0_gram349_right.bind (run row27034Orientation.signs 19 0x42303210429692b4b963324142312140b410b310429692b3b963423121b0b260b16063406120) = box27034_0_gram351_run0 :=
  box27034_0_gram351_run0_eq

def box27034_0_gram351 : Tree 12 := .close 19 0x42303210429692b4b963324142312140b410b310429692b3b963423121b0b260b16063406120
private theorem box27034_0_gram351_checked : box27034_0_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram351_run (by decide +kernel)

def box27034_0_gram349 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (132702028681120) box27034_0_gram350 box27034_0_gram351
private theorem box27034_0_gram349_checked : box27034_0_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram348_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram349_run box27034_0_gram349_left_eq box27034_0_gram349_right_eq box27034_0_gram350_checked box27034_0_gram351_checked

private def box27034_0_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram348_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_0_gram352_run0 : Option (Grid 12) := box27034_0_gram352_run0Rows.map Grid.ofRows
private theorem box27034_0_gram352_run0_eq : (box27034_0_gram348_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_0_gram352_run0 := by decide +kernel

private theorem box27034_0_gram352_run : box27034_0_gram348_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_0_gram352_run0 :=
  box27034_0_gram352_run0_eq

private def box27034_0_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram352_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram352_left : Option (Grid 12) := box27034_0_gram352_leftRows.map Grid.ofRows
private theorem box27034_0_gram352_left_eq : splitChild? row27034Orientation.signs box27034_0_gram352_run0 0 0 0 6 (132702028681120) false = box27034_0_gram352_left := by decide +kernel

private def box27034_0_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram352_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram352_right : Option (Grid 12) := box27034_0_gram352_rightRows.map Grid.ofRows
private theorem box27034_0_gram352_right_eq : splitChild? row27034Orientation.signs box27034_0_gram352_run0 0 0 0 6 (132702028681120) true = box27034_0_gram352_right := by decide +kernel

private def box27034_0_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram352_left.bind (run row27034Orientation.signs 29 0x4296926492b3b96363214260324061406420b3103210429692b3b963324142312140b120b31032104296936492b3b963423121b0b260b1606340))).map Grid.toRows)
private def box27034_0_gram353_run0 : Option (Grid 12) := box27034_0_gram353_run0Rows.map Grid.ofRows
private theorem box27034_0_gram353_run0_eq : (box27034_0_gram352_left.bind (run row27034Orientation.signs 29 0x4296926492b3b96363214260324061406420b3103210429692b3b963324142312140b120b31032104296936492b3b963423121b0b260b1606340)) = box27034_0_gram353_run0 := by decide +kernel

private theorem box27034_0_gram353_run : box27034_0_gram352_left.bind (run row27034Orientation.signs 29 0x4296926492b3b96363214260324061406420b3103210429692b3b963324142312140b120b31032104296936492b3b963423121b0b260b1606340) = box27034_0_gram353_run0 :=
  box27034_0_gram353_run0_eq

def box27034_0_gram353 : Tree 12 := .close 29 0x4296926492b3b96363214260324061406420b3103210429692b3b963324142312140b120b31032104296936492b3b963423121b0b260b1606340
private theorem box27034_0_gram353_checked : box27034_0_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram352_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram353_run (by decide +kernel)

private def box27034_0_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram352_right.bind (run row27034Orientation.signs 16 0x42303210429692b3b9633241214032104296936492b3b963423121b0b2606340))).map Grid.toRows)
private def box27034_0_gram354_run0 : Option (Grid 12) := box27034_0_gram354_run0Rows.map Grid.ofRows
private theorem box27034_0_gram354_run0_eq : (box27034_0_gram352_right.bind (run row27034Orientation.signs 16 0x42303210429692b3b9633241214032104296936492b3b963423121b0b2606340)) = box27034_0_gram354_run0 := by decide +kernel

private theorem box27034_0_gram354_run : box27034_0_gram352_right.bind (run row27034Orientation.signs 16 0x42303210429692b3b9633241214032104296936492b3b963423121b0b2606340) = box27034_0_gram354_run0 :=
  box27034_0_gram354_run0_eq

def box27034_0_gram354 : Tree 12 := .close 16 0x42303210429692b3b9633241214032104296936492b3b963423121b0b2606340
private theorem box27034_0_gram354_checked : box27034_0_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram352_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram354_run (by decide +kernel)

def box27034_0_gram352 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (132702028681120) box27034_0_gram353 box27034_0_gram354
private theorem box27034_0_gram352_checked : box27034_0_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram348_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram352_run box27034_0_gram352_left_eq box27034_0_gram352_right_eq box27034_0_gram353_checked box27034_0_gram354_checked

def box27034_0_gram348 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (132332135578759) box27034_0_gram349 box27034_0_gram352
private theorem box27034_0_gram348_checked : box27034_0_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram347_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram348_run box27034_0_gram348_left_eq box27034_0_gram348_right_eq box27034_0_gram349_checked box27034_0_gram352_checked

private theorem box27034_0_gram355_run : box27034_0_gram347_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram347_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram347_right

private def box27034_0_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram347_right 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram355_left : Option (Grid 12) := box27034_0_gram355_leftRows.map Grid.ofRows
private theorem box27034_0_gram355_left_eq : splitChild? row27034Orientation.signs box27034_0_gram347_right 0 0 0 11 (132332135578759) false = box27034_0_gram355_left := by decide +kernel

private def box27034_0_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram347_right 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram355_right : Option (Grid 12) := box27034_0_gram355_rightRows.map Grid.ofRows
private theorem box27034_0_gram355_right_eq : splitChild? row27034Orientation.signs box27034_0_gram347_right 0 0 0 11 (132332135578759) true = box27034_0_gram355_right := by decide +kernel

private def box27034_0_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram355_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130))).map Grid.toRows)
private def box27034_0_gram356_run0 : Option (Grid 12) := box27034_0_gram356_run0Rows.map Grid.ofRows
private theorem box27034_0_gram356_run0_eq : (box27034_0_gram355_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130)) = box27034_0_gram356_run0 := by decide +kernel

private theorem box27034_0_gram356_run : box27034_0_gram355_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130) = box27034_0_gram356_run0 :=
  box27034_0_gram356_run0_eq

private def box27034_0_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram356_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram356_left : Option (Grid 12) := box27034_0_gram356_leftRows.map Grid.ofRows
private theorem box27034_0_gram356_left_eq : splitChild? row27034Orientation.signs box27034_0_gram356_run0 0 0 0 6 (132702028681120) false = box27034_0_gram356_left := by decide +kernel

private def box27034_0_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram356_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram356_right : Option (Grid 12) := box27034_0_gram356_rightRows.map Grid.ofRows
private theorem box27034_0_gram356_right_eq : splitChild? row27034Orientation.signs box27034_0_gram356_run0 0 0 0 6 (132702028681120) true = box27034_0_gram356_right := by decide +kernel

private def box27034_0_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram356_left.bind (run row27034Orientation.signs 14 0x429692b3b96363403240b31063109364b2604260b160634061406310))).map Grid.toRows)
private def box27034_0_gram357_run0 : Option (Grid 12) := box27034_0_gram357_run0Rows.map Grid.ofRows
private theorem box27034_0_gram357_run0_eq : (box27034_0_gram356_left.bind (run row27034Orientation.signs 14 0x429692b3b96363403240b31063109364b2604260b160634061406310)) = box27034_0_gram357_run0 := by decide +kernel

private theorem box27034_0_gram357_run : box27034_0_gram356_left.bind (run row27034Orientation.signs 14 0x429692b3b96363403240b31063109364b2604260b160634061406310) = box27034_0_gram357_run0 :=
  box27034_0_gram357_run0_eq

def box27034_0_gram357 : Tree 12 := .close 14 0x429692b3b96363403240b31063109364b2604260b160634061406310
private theorem box27034_0_gram357_checked : box27034_0_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram356_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram357_run (by decide +kernel)

private def box27034_0_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram356_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31063103210936421b0b2604260b160634061406120))).map Grid.toRows)
private def box27034_0_gram358_run0 : Option (Grid 12) := box27034_0_gram358_run0Rows.map Grid.ofRows
private theorem box27034_0_gram358_run0_eq : (box27034_0_gram356_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31063103210936421b0b2604260b160634061406120)) = box27034_0_gram358_run0 := by decide +kernel

private theorem box27034_0_gram358_run : box27034_0_gram356_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31063103210936421b0b2604260b160634061406120) = box27034_0_gram358_run0 :=
  box27034_0_gram358_run0_eq

def box27034_0_gram358 : Tree 12 := .close 14 0x429692b3b963b31063103210936421b0b2604260b160634061406120
private theorem box27034_0_gram358_checked : box27034_0_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram358_run (by decide +kernel)

def box27034_0_gram356 : Tree 12 := .split 6 0x4231421061b021b0b260b130 0 6 (132702028681120) box27034_0_gram357 box27034_0_gram358
private theorem box27034_0_gram356_checked : box27034_0_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram355_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram356_run box27034_0_gram356_left_eq box27034_0_gram356_right_eq box27034_0_gram357_checked box27034_0_gram358_checked

private def box27034_0_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram355_right.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_0_gram359_run0 : Option (Grid 12) := box27034_0_gram359_run0Rows.map Grid.ofRows
private theorem box27034_0_gram359_run0_eq : (box27034_0_gram355_right.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_0_gram359_run0 := by decide +kernel

private theorem box27034_0_gram359_run : box27034_0_gram355_right.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_0_gram359_run0 :=
  box27034_0_gram359_run0_eq

private def box27034_0_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram359_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram359_left : Option (Grid 12) := box27034_0_gram359_leftRows.map Grid.ofRows
private theorem box27034_0_gram359_left_eq : splitChild? row27034Orientation.signs box27034_0_gram359_run0 0 0 0 6 (132702028681120) false = box27034_0_gram359_left := by decide +kernel

private def box27034_0_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram359_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram359_right : Option (Grid 12) := box27034_0_gram359_rightRows.map Grid.ofRows
private theorem box27034_0_gram359_right_eq : splitChild? row27034Orientation.signs box27034_0_gram359_run0 0 0 0 6 (132702028681120) true = box27034_0_gram359_right := by decide +kernel

private def box27034_0_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram359_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_0_gram360_run0 : Option (Grid 12) := box27034_0_gram360_run0Rows.map Grid.ofRows
private theorem box27034_0_gram360_run0_eq : (box27034_0_gram359_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_0_gram360_run0 := by decide +kernel

private theorem box27034_0_gram360_run : box27034_0_gram359_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_0_gram360_run0 :=
  box27034_0_gram360_run0_eq

def box27034_0_gram360 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_0_gram360_checked : box27034_0_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram360_run (by decide +kernel)

private def box27034_0_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram359_right.bind (run row27034Orientation.signs 21 0x209690b460b4b964b064906492b3b96364b0b460b410b310631032109364b260b1602160634061406120))).map Grid.toRows)
private def box27034_0_gram361_run0 : Option (Grid 12) := box27034_0_gram361_run0Rows.map Grid.ofRows
private theorem box27034_0_gram361_run0_eq : (box27034_0_gram359_right.bind (run row27034Orientation.signs 21 0x209690b460b4b964b064906492b3b96364b0b460b410b310631032109364b260b1602160634061406120)) = box27034_0_gram361_run0 := by decide +kernel

private theorem box27034_0_gram361_run : box27034_0_gram359_right.bind (run row27034Orientation.signs 21 0x209690b460b4b964b064906492b3b96364b0b460b410b310631032109364b260b1602160634061406120) = box27034_0_gram361_run0 :=
  box27034_0_gram361_run0_eq

def box27034_0_gram361 : Tree 12 := .close 21 0x209690b460b4b964b064906492b3b96364b0b460b410b310631032109364b260b1602160634061406120
private theorem box27034_0_gram361_checked : box27034_0_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram361_run (by decide +kernel)

def box27034_0_gram359 : Tree 12 := .split 3 0x61b0b430b310 0 6 (132702028681120) box27034_0_gram360 box27034_0_gram361
private theorem box27034_0_gram359_checked : box27034_0_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram355_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram359_run box27034_0_gram359_left_eq box27034_0_gram359_right_eq box27034_0_gram360_checked box27034_0_gram361_checked

def box27034_0_gram355 : Tree 12 := .split 0 0x0 0 11 (132332135578759) box27034_0_gram356 box27034_0_gram359
private theorem box27034_0_gram355_checked : box27034_0_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram347_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram355_run box27034_0_gram355_left_eq box27034_0_gram355_right_eq box27034_0_gram356_checked box27034_0_gram359_checked

def box27034_0_gram347 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram348 box27034_0_gram355
private theorem box27034_0_gram347_checked : box27034_0_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram347_run box27034_0_gram347_left_eq box27034_0_gram347_right_eq box27034_0_gram348_checked box27034_0_gram355_checked

private def box27034_0_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram346_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_0_gram362_run0 : Option (Grid 12) := box27034_0_gram362_run0Rows.map Grid.ofRows
private theorem box27034_0_gram362_run0_eq : (box27034_0_gram346_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_0_gram362_run0 := by decide +kernel

private theorem box27034_0_gram362_run : box27034_0_gram346_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_0_gram362_run0 :=
  box27034_0_gram362_run0_eq

private def box27034_0_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram362_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram362_left : Option (Grid 12) := box27034_0_gram362_leftRows.map Grid.ofRows
private theorem box27034_0_gram362_left_eq : splitChild? row27034Orientation.signs box27034_0_gram362_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram362_left := by decide +kernel

private def box27034_0_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram362_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram362_right : Option (Grid 12) := box27034_0_gram362_rightRows.map Grid.ofRows
private theorem box27034_0_gram362_right_eq : splitChild? row27034Orientation.signs box27034_0_gram362_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram362_right := by decide +kernel

private def box27034_0_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram362_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340))).map Grid.toRows)
private def box27034_0_gram363_run0 : Option (Grid 12) := box27034_0_gram363_run0Rows.map Grid.ofRows
private theorem box27034_0_gram363_run0_eq : (box27034_0_gram362_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340)) = box27034_0_gram363_run0 := by decide +kernel

private theorem box27034_0_gram363_run : box27034_0_gram362_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340) = box27034_0_gram363_run0 :=
  box27034_0_gram363_run0_eq

private def box27034_0_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram363_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram363_left : Option (Grid 12) := box27034_0_gram363_leftRows.map Grid.ofRows
private theorem box27034_0_gram363_left_eq : splitChild? row27034Orientation.signs box27034_0_gram363_run0 0 0 0 11 (132332135578759) false = box27034_0_gram363_left := by decide +kernel

private def box27034_0_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram363_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram363_right : Option (Grid 12) := box27034_0_gram363_rightRows.map Grid.ofRows
private theorem box27034_0_gram363_right_eq : splitChild? row27034Orientation.signs box27034_0_gram363_run0 0 0 0 11 (132332135578759) true = box27034_0_gram363_right := by decide +kernel

private def box27034_0_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram363_left.bind (run row27034Orientation.signs 15 0x324042303210429692b3324121403210429692b3b963423121b0b260b310))).map Grid.toRows)
private def box27034_0_gram364_run0 : Option (Grid 12) := box27034_0_gram364_run0Rows.map Grid.ofRows
private theorem box27034_0_gram364_run0_eq : (box27034_0_gram363_left.bind (run row27034Orientation.signs 15 0x324042303210429692b3324121403210429692b3b963423121b0b260b310)) = box27034_0_gram364_run0 := by decide +kernel

private theorem box27034_0_gram364_run : box27034_0_gram363_left.bind (run row27034Orientation.signs 15 0x324042303210429692b3324121403210429692b3b963423121b0b260b310) = box27034_0_gram364_run0 :=
  box27034_0_gram364_run0_eq

def box27034_0_gram364 : Tree 12 := .close 15 0x324042303210429692b3324121403210429692b3b963423121b0b260b310
private theorem box27034_0_gram364_checked : box27034_0_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram363_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram364_run (by decide +kernel)

private def box27034_0_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram363_right.bind (run row27034Orientation.signs 17 0x42303210429692b332412140b3103210429692b3b963423121b0b260b140b120b310))).map Grid.toRows)
private def box27034_0_gram365_run0 : Option (Grid 12) := box27034_0_gram365_run0Rows.map Grid.ofRows
private theorem box27034_0_gram365_run0_eq : (box27034_0_gram363_right.bind (run row27034Orientation.signs 17 0x42303210429692b332412140b3103210429692b3b963423121b0b260b140b120b310)) = box27034_0_gram365_run0 := by decide +kernel

private theorem box27034_0_gram365_run : box27034_0_gram363_right.bind (run row27034Orientation.signs 17 0x42303210429692b332412140b3103210429692b3b963423121b0b260b140b120b310) = box27034_0_gram365_run0 :=
  box27034_0_gram365_run0_eq

def box27034_0_gram365 : Tree 12 := .close 17 0x42303210429692b332412140b3103210429692b3b963423121b0b260b140b120b310
private theorem box27034_0_gram365_checked : box27034_0_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram363_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram365_run (by decide +kernel)

def box27034_0_gram363 : Tree 12 := .split 8 0x3210936421b0b140b496429663946340 0 11 (132332135578759) box27034_0_gram364 box27034_0_gram365
private theorem box27034_0_gram363_checked : box27034_0_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram362_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram363_run box27034_0_gram363_left_eq box27034_0_gram363_right_eq box27034_0_gram364_checked box27034_0_gram365_checked

private def box27034_0_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram362_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_0_gram366_run0 : Option (Grid 12) := box27034_0_gram366_run0Rows.map Grid.ofRows
private theorem box27034_0_gram366_run0_eq : (box27034_0_gram362_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_0_gram366_run0 := by decide +kernel

private theorem box27034_0_gram366_run : box27034_0_gram362_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_0_gram366_run0 :=
  box27034_0_gram366_run0_eq

private def box27034_0_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram366_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram366_left : Option (Grid 12) := box27034_0_gram366_leftRows.map Grid.ofRows
private theorem box27034_0_gram366_left_eq : splitChild? row27034Orientation.signs box27034_0_gram366_run0 0 0 0 11 (132332135578759) false = box27034_0_gram366_left := by decide +kernel

private def box27034_0_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram366_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram366_right : Option (Grid 12) := box27034_0_gram366_rightRows.map Grid.ofRows
private theorem box27034_0_gram366_right_eq : splitChild? row27034Orientation.signs box27034_0_gram366_run0 0 0 0 11 (132332135578759) true = box27034_0_gram366_right := by decide +kernel

private def box27034_0_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram366_left.bind (run row27034Orientation.signs 4 0x42314210321021b0))).map Grid.toRows)
private def box27034_0_gram367_run0 : Option (Grid 12) := box27034_0_gram367_run0Rows.map Grid.ofRows
private theorem box27034_0_gram367_run0_eq : (box27034_0_gram366_left.bind (run row27034Orientation.signs 4 0x42314210321021b0)) = box27034_0_gram367_run0 := by decide +kernel

private theorem box27034_0_gram367_run : box27034_0_gram366_left.bind (run row27034Orientation.signs 4 0x42314210321021b0) = box27034_0_gram367_run0 :=
  box27034_0_gram367_run0_eq

private def box27034_0_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram367_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram367_left : Option (Grid 12) := box27034_0_gram367_leftRows.map Grid.ofRows
private theorem box27034_0_gram367_left_eq : splitChild? row27034Orientation.signs box27034_0_gram367_run0 0 0 0 6 (180338888924004) false = box27034_0_gram367_left := by decide +kernel

private def box27034_0_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram367_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram367_right : Option (Grid 12) := box27034_0_gram367_rightRows.map Grid.ofRows
private theorem box27034_0_gram367_right_eq : splitChild? row27034Orientation.signs box27034_0_gram367_run0 0 0 0 6 (180338888924004) true = box27034_0_gram367_right := by decide +kernel

private def box27034_0_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram367_left.bind (run row27034Orientation.signs 23 0x429692b3b9634231634021406420b3104296936492b3b963b120b31063103210936421b0b2604260b16063406140))).map Grid.toRows)
private def box27034_0_gram368_run0 : Option (Grid 12) := box27034_0_gram368_run0Rows.map Grid.ofRows
private theorem box27034_0_gram368_run0_eq : (box27034_0_gram367_left.bind (run row27034Orientation.signs 23 0x429692b3b9634231634021406420b3104296936492b3b963b120b31063103210936421b0b2604260b16063406140)) = box27034_0_gram368_run0 := by decide +kernel

private theorem box27034_0_gram368_run : box27034_0_gram367_left.bind (run row27034Orientation.signs 23 0x429692b3b9634231634021406420b3104296936492b3b963b120b31063103210936421b0b2604260b16063406140) = box27034_0_gram368_run0 :=
  box27034_0_gram368_run0_eq

def box27034_0_gram368 : Tree 12 := .close 23 0x429692b3b9634231634021406420b3104296936492b3b963b120b31063103210936421b0b2604260b16063406140
private theorem box27034_0_gram368_checked : box27034_0_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram367_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram368_run (by decide +kernel)

private def box27034_0_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram367_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_0_gram369_run0 : Option (Grid 12) := box27034_0_gram369_run0Rows.map Grid.ofRows
private theorem box27034_0_gram369_run0_eq : (box27034_0_gram367_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120)) = box27034_0_gram369_run0 := by decide +kernel

private theorem box27034_0_gram369_run : box27034_0_gram367_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120) = box27034_0_gram369_run0 :=
  box27034_0_gram369_run0_eq

def box27034_0_gram369 : Tree 12 := .close 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120
private theorem box27034_0_gram369_checked : box27034_0_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram367_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram369_run (by decide +kernel)

def box27034_0_gram367 : Tree 12 := .split 4 0x42314210321021b0 0 6 (180338888924004) box27034_0_gram368 box27034_0_gram369
private theorem box27034_0_gram367_checked : box27034_0_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram366_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram367_run box27034_0_gram367_left_eq box27034_0_gram367_right_eq box27034_0_gram368_checked box27034_0_gram369_checked

private def box27034_0_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram366_right.bind (run row27034Orientation.signs 24 0x324042303210429692b321404230321032412140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_0_gram370_run0 : Option (Grid 12) := box27034_0_gram370_run0Rows.map Grid.ofRows
private theorem box27034_0_gram370_run0_eq : (box27034_0_gram366_right.bind (run row27034Orientation.signs 24 0x324042303210429692b321404230321032412140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_0_gram370_run0 := by decide +kernel

private theorem box27034_0_gram370_run : box27034_0_gram366_right.bind (run row27034Orientation.signs 24 0x324042303210429692b321404230321032412140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_0_gram370_run0 :=
  box27034_0_gram370_run0_eq

def box27034_0_gram370 : Tree 12 := .close 24 0x324042303210429692b321404230321032412140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_0_gram370_checked : box27034_0_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram366_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram370_run (by decide +kernel)

def box27034_0_gram366 : Tree 12 := .split 2 0x93646340 0 11 (132332135578759) box27034_0_gram367 box27034_0_gram370
private theorem box27034_0_gram366_checked : box27034_0_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram362_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram366_run box27034_0_gram366_left_eq box27034_0_gram366_right_eq box27034_0_gram367_checked box27034_0_gram370_checked

def box27034_0_gram362 : Tree 12 := .split 3 0xb120b2606120 4 6 (-156520458802562) box27034_0_gram363 box27034_0_gram366
private theorem box27034_0_gram362_checked : box27034_0_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram346_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram362_run box27034_0_gram362_left_eq box27034_0_gram362_right_eq box27034_0_gram363_checked box27034_0_gram366_checked

def box27034_0_gram346 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box27034_0_gram347 box27034_0_gram362
private theorem box27034_0_gram346_checked : box27034_0_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram345_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram346_run box27034_0_gram346_left_eq box27034_0_gram346_right_eq box27034_0_gram347_checked box27034_0_gram362_checked

private def box27034_0_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram345_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_0_gram371_run0 : Option (Grid 12) := box27034_0_gram371_run0Rows.map Grid.ofRows
private theorem box27034_0_gram371_run0_eq : (box27034_0_gram345_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_0_gram371_run0 := by decide +kernel

private theorem box27034_0_gram371_run : box27034_0_gram345_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_0_gram371_run0 :=
  box27034_0_gram371_run0_eq

private def box27034_0_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram371_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram371_left : Option (Grid 12) := box27034_0_gram371_leftRows.map Grid.ofRows
private theorem box27034_0_gram371_left_eq : splitChild? row27034Orientation.signs box27034_0_gram371_run0 0 0 0 6 (156520458802562) false = box27034_0_gram371_left := by decide +kernel

private def box27034_0_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram371_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram371_right : Option (Grid 12) := box27034_0_gram371_rightRows.map Grid.ofRows
private theorem box27034_0_gram371_right_eq : splitChild? row27034Orientation.signs box27034_0_gram371_run0 0 0 0 6 (156520458802562) true = box27034_0_gram371_right := by decide +kernel

private def box27034_0_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram371_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_0_gram372_run0 : Option (Grid 12) := box27034_0_gram372_run0Rows.map Grid.ofRows
private theorem box27034_0_gram372_run0_eq : (box27034_0_gram371_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_0_gram372_run0 := by decide +kernel

private theorem box27034_0_gram372_run : box27034_0_gram371_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_0_gram372_run0 :=
  box27034_0_gram372_run0_eq

private def box27034_0_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram372_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram372_left : Option (Grid 12) := box27034_0_gram372_leftRows.map Grid.ofRows
private theorem box27034_0_gram372_left_eq : splitChild? row27034Orientation.signs box27034_0_gram372_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram372_left := by decide +kernel

private def box27034_0_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram372_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram372_right : Option (Grid 12) := box27034_0_gram372_rightRows.map Grid.ofRows
private theorem box27034_0_gram372_right_eq : splitChild? row27034Orientation.signs box27034_0_gram372_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram372_right := by decide +kernel

private def box27034_0_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram372_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_0_gram373_run0 : Option (Grid 12) := box27034_0_gram373_run0Rows.map Grid.ofRows
private theorem box27034_0_gram373_run0_eq : (box27034_0_gram372_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_0_gram373_run0 := by decide +kernel

private theorem box27034_0_gram373_run : box27034_0_gram372_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_0_gram373_run0 :=
  box27034_0_gram373_run0_eq

private def box27034_0_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram373_run0 0 0 0 11 (180215591223217) false).map Grid.toRows)
private def box27034_0_gram373_left : Option (Grid 12) := box27034_0_gram373_leftRows.map Grid.ofRows
private theorem box27034_0_gram373_left_eq : splitChild? row27034Orientation.signs box27034_0_gram373_run0 0 0 0 11 (180215591223217) false = box27034_0_gram373_left := by decide +kernel

private def box27034_0_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram373_run0 0 0 0 11 (180215591223217) true).map Grid.toRows)
private def box27034_0_gram373_right : Option (Grid 12) := box27034_0_gram373_rightRows.map Grid.ofRows
private theorem box27034_0_gram373_right_eq : splitChild? row27034Orientation.signs box27034_0_gram373_run0 0 0 0 11 (180215591223217) true = box27034_0_gram373_right := by decide +kernel

private def box27034_0_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram373_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b3103210429621b0b120b210b260b130))).map Grid.toRows)
private def box27034_0_gram374_run0 : Option (Grid 12) := box27034_0_gram374_run0Rows.map Grid.ofRows
private theorem box27034_0_gram374_run0_eq : (box27034_0_gram373_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b3103210429621b0b120b210b260b130)) = box27034_0_gram374_run0 := by decide +kernel

private theorem box27034_0_gram374_run : box27034_0_gram373_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b3103210429621b0b120b210b260b130) = box27034_0_gram374_run0 :=
  box27034_0_gram374_run0_eq

def box27034_0_gram374 : Tree 12 := .close 17 0x31203240324142312140429692b3b9634231b3103210429621b0b120b210b260b130
private theorem box27034_0_gram374_checked : box27034_0_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram374_run (by decide +kernel)

private def box27034_0_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram373_right.bind (run row27034Orientation.signs 10 0xb130b39693b4b963b943b431b430b130b120b310))).map Grid.toRows)
private def box27034_0_gram375_run0 : Option (Grid 12) := box27034_0_gram375_run0Rows.map Grid.ofRows
private theorem box27034_0_gram375_run0_eq : (box27034_0_gram373_right.bind (run row27034Orientation.signs 10 0xb130b39693b4b963b943b431b430b130b120b310)) = box27034_0_gram375_run0 := by decide +kernel

private theorem box27034_0_gram375_run : box27034_0_gram373_right.bind (run row27034Orientation.signs 10 0xb130b39693b4b963b943b431b430b130b120b310) = box27034_0_gram375_run0 :=
  box27034_0_gram375_run0_eq

def box27034_0_gram375 : Tree 12 := .close 10 0xb130b39693b4b963b943b431b430b130b120b310
private theorem box27034_0_gram375_checked : box27034_0_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram375_run (by decide +kernel)

def box27034_0_gram373 : Tree 12 := .split 3 0x936463946340 0 11 (180215591223217) box27034_0_gram374 box27034_0_gram375
private theorem box27034_0_gram373_checked : box27034_0_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram372_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram373_run box27034_0_gram373_left_eq box27034_0_gram373_right_eq box27034_0_gram374_checked box27034_0_gram375_checked

private theorem box27034_0_gram376_run : box27034_0_gram372_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram372_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram372_right

private def box27034_0_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram372_right 0 0 0 11 (180215591223217) false).map Grid.toRows)
private def box27034_0_gram376_left : Option (Grid 12) := box27034_0_gram376_leftRows.map Grid.ofRows
private theorem box27034_0_gram376_left_eq : splitChild? row27034Orientation.signs box27034_0_gram372_right 0 0 0 11 (180215591223217) false = box27034_0_gram376_left := by decide +kernel

private def box27034_0_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram372_right 0 0 0 11 (180215591223217) true).map Grid.toRows)
private def box27034_0_gram376_right : Option (Grid 12) := box27034_0_gram376_rightRows.map Grid.ofRows
private theorem box27034_0_gram376_right_eq : splitChild? row27034Orientation.signs box27034_0_gram372_right 0 0 0 11 (180215591223217) true = box27034_0_gram376_right := by decide +kernel

private def box27034_0_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram376_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260))).map Grid.toRows)
private def box27034_0_gram377_run0 : Option (Grid 12) := box27034_0_gram377_run0Rows.map Grid.ofRows
private theorem box27034_0_gram377_run0_eq : (box27034_0_gram376_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260)) = box27034_0_gram377_run0 := by decide +kernel

private theorem box27034_0_gram377_run : box27034_0_gram376_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260) = box27034_0_gram377_run0 :=
  box27034_0_gram377_run0_eq

def box27034_0_gram377 : Tree 12 := .close 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260
private theorem box27034_0_gram377_checked : box27034_0_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram377_run (by decide +kernel)

private def box27034_0_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram376_right.bind (run row27034Orientation.signs 10 0x312032b663b4b431b260b430b230b130b120b310))).map Grid.toRows)
private def box27034_0_gram378_run0 : Option (Grid 12) := box27034_0_gram378_run0Rows.map Grid.ofRows
private theorem box27034_0_gram378_run0_eq : (box27034_0_gram376_right.bind (run row27034Orientation.signs 10 0x312032b663b4b431b260b430b230b130b120b310)) = box27034_0_gram378_run0 := by decide +kernel

private theorem box27034_0_gram378_run : box27034_0_gram376_right.bind (run row27034Orientation.signs 10 0x312032b663b4b431b260b430b230b130b120b310) = box27034_0_gram378_run0 :=
  box27034_0_gram378_run0_eq

def box27034_0_gram378 : Tree 12 := .close 10 0x312032b663b4b431b260b430b230b130b120b310
private theorem box27034_0_gram378_checked : box27034_0_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram378_run (by decide +kernel)

def box27034_0_gram376 : Tree 12 := .split 0 0x0 0 11 (180215591223217) box27034_0_gram377 box27034_0_gram378
private theorem box27034_0_gram376_checked : box27034_0_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram376_run box27034_0_gram376_left_eq box27034_0_gram376_right_eq box27034_0_gram377_checked box27034_0_gram378_checked

def box27034_0_gram372 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-156520458802562) box27034_0_gram373 box27034_0_gram376
private theorem box27034_0_gram372_checked : box27034_0_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram371_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram372_run box27034_0_gram372_left_eq box27034_0_gram372_right_eq box27034_0_gram373_checked box27034_0_gram376_checked

private def box27034_0_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram371_right.bind (run row27034Orientation.signs 7 0xb210b143b410b310b120b2606120))).map Grid.toRows)
private def box27034_0_gram379_run0 : Option (Grid 12) := box27034_0_gram379_run0Rows.map Grid.ofRows
private theorem box27034_0_gram379_run0_eq : (box27034_0_gram371_right.bind (run row27034Orientation.signs 7 0xb210b143b410b310b120b2606120)) = box27034_0_gram379_run0 := by decide +kernel

private theorem box27034_0_gram379_run : box27034_0_gram371_right.bind (run row27034Orientation.signs 7 0xb210b143b410b310b120b2606120) = box27034_0_gram379_run0 :=
  box27034_0_gram379_run0_eq

private def box27034_0_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram379_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram379_left : Option (Grid 12) := box27034_0_gram379_leftRows.map Grid.ofRows
private theorem box27034_0_gram379_left_eq : splitChild? row27034Orientation.signs box27034_0_gram379_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram379_left := by decide +kernel

private def box27034_0_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram379_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram379_right : Option (Grid 12) := box27034_0_gram379_rightRows.map Grid.ofRows
private theorem box27034_0_gram379_right_eq : splitChild? row27034Orientation.signs box27034_0_gram379_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram379_right := by decide +kernel

private def box27034_0_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram379_left.bind (run row27034Orientation.signs 21 0x42303210429692b3b26132412140429692b3b963b2614231213032109364213032b64296639463406140))).map Grid.toRows)
private def box27034_0_gram380_run0 : Option (Grid 12) := box27034_0_gram380_run0Rows.map Grid.ofRows
private theorem box27034_0_gram380_run0_eq : (box27034_0_gram379_left.bind (run row27034Orientation.signs 21 0x42303210429692b3b26132412140429692b3b963b2614231213032109364213032b64296639463406140)) = box27034_0_gram380_run0 := by decide +kernel

private theorem box27034_0_gram380_run : box27034_0_gram379_left.bind (run row27034Orientation.signs 21 0x42303210429692b3b26132412140429692b3b963b2614231213032109364213032b64296639463406140) = box27034_0_gram380_run0 :=
  box27034_0_gram380_run0_eq

def box27034_0_gram380 : Tree 12 := .close 21 0x42303210429692b3b26132412140429692b3b963b2614231213032109364213032b64296639463406140
private theorem box27034_0_gram380_checked : box27034_0_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram380_run (by decide +kernel)

private def box27034_0_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram379_right.bind (run row27034Orientation.signs 12 0x32403210324121404231213042103210213042b632b66340))).map Grid.toRows)
private def box27034_0_gram381_run0 : Option (Grid 12) := box27034_0_gram381_run0Rows.map Grid.ofRows
private theorem box27034_0_gram381_run0_eq : (box27034_0_gram379_right.bind (run row27034Orientation.signs 12 0x32403210324121404231213042103210213042b632b66340)) = box27034_0_gram381_run0 := by decide +kernel

private theorem box27034_0_gram381_run : box27034_0_gram379_right.bind (run row27034Orientation.signs 12 0x32403210324121404231213042103210213042b632b66340) = box27034_0_gram381_run0 :=
  box27034_0_gram381_run0_eq

def box27034_0_gram381 : Tree 12 := .close 12 0x32403210324121404231213042103210213042b632b66340
private theorem box27034_0_gram381_checked : box27034_0_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram381_run (by decide +kernel)

def box27034_0_gram379 : Tree 12 := .split 7 0xb210b143b410b310b120b2606120 4 6 (-156520458802562) box27034_0_gram380 box27034_0_gram381
private theorem box27034_0_gram379_checked : box27034_0_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram371_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram379_run box27034_0_gram379_left_eq box27034_0_gram379_right_eq box27034_0_gram380_checked box27034_0_gram381_checked

def box27034_0_gram371 : Tree 12 := .split 1 0xb430 0 6 (156520458802562) box27034_0_gram372 box27034_0_gram379
private theorem box27034_0_gram371_checked : box27034_0_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram345_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram371_run box27034_0_gram371_left_eq box27034_0_gram371_right_eq box27034_0_gram372_checked box27034_0_gram379_checked

def box27034_0_gram345 : Tree 12 := .split 1 0x6394 0 11 (156273863400988) box27034_0_gram346 box27034_0_gram371
private theorem box27034_0_gram345_checked : box27034_0_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram344_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram345_run box27034_0_gram345_left_eq box27034_0_gram345_right_eq box27034_0_gram346_checked box27034_0_gram371_checked

private theorem box27034_0_gram382_run : box27034_0_gram344_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram344_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram344_right

private def box27034_0_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram344_right 0 0 0 11 (156273863400988) false).map Grid.toRows)
private def box27034_0_gram382_left : Option (Grid 12) := box27034_0_gram382_leftRows.map Grid.ofRows
private theorem box27034_0_gram382_left_eq : splitChild? row27034Orientation.signs box27034_0_gram344_right 0 0 0 11 (156273863400988) false = box27034_0_gram382_left := by decide +kernel

private def box27034_0_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram344_right 0 0 0 11 (156273863400988) true).map Grid.toRows)
private def box27034_0_gram382_right : Option (Grid 12) := box27034_0_gram382_rightRows.map Grid.ofRows
private theorem box27034_0_gram382_right_eq : splitChild? row27034Orientation.signs box27034_0_gram344_right 0 0 0 11 (156273863400988) true = box27034_0_gram382_right := by decide +kernel

private def box27034_0_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram382_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_0_gram383_run0 : Option (Grid 12) := box27034_0_gram383_run0Rows.map Grid.ofRows
private theorem box27034_0_gram383_run0_eq : (box27034_0_gram382_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_0_gram383_run0 := by decide +kernel

private theorem box27034_0_gram383_run : box27034_0_gram382_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_0_gram383_run0 :=
  box27034_0_gram383_run0_eq

private def box27034_0_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram383_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram383_left : Option (Grid 12) := box27034_0_gram383_leftRows.map Grid.ofRows
private theorem box27034_0_gram383_left_eq : splitChild? row27034Orientation.signs box27034_0_gram383_run0 0 0 0 6 (156520458802562) false = box27034_0_gram383_left := by decide +kernel

private def box27034_0_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram383_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram383_right : Option (Grid 12) := box27034_0_gram383_rightRows.map Grid.ofRows
private theorem box27034_0_gram383_right_eq : splitChild? row27034Orientation.signs box27034_0_gram383_run0 0 0 0 6 (156520458802562) true = box27034_0_gram383_right := by decide +kernel

private def box27034_0_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram383_left.bind (run row27034Orientation.signs 2 0x6320b260))).map Grid.toRows)
private def box27034_0_gram384_run0 : Option (Grid 12) := box27034_0_gram384_run0Rows.map Grid.ofRows
private theorem box27034_0_gram384_run0_eq : (box27034_0_gram383_left.bind (run row27034Orientation.signs 2 0x6320b260)) = box27034_0_gram384_run0 := by decide +kernel

private theorem box27034_0_gram384_run : box27034_0_gram383_left.bind (run row27034Orientation.signs 2 0x6320b260) = box27034_0_gram384_run0 :=
  box27034_0_gram384_run0_eq

private def box27034_0_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram384_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram384_left : Option (Grid 12) := box27034_0_gram384_leftRows.map Grid.ofRows
private theorem box27034_0_gram384_left_eq : splitChild? row27034Orientation.signs box27034_0_gram384_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram384_left := by decide +kernel

private def box27034_0_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram384_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram384_right : Option (Grid 12) := box27034_0_gram384_rightRows.map Grid.ofRows
private theorem box27034_0_gram384_right_eq : splitChild? row27034Orientation.signs box27034_0_gram384_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram384_right := by decide +kernel

private theorem box27034_0_gram385_run : box27034_0_gram384_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram384_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram384_left

private def box27034_0_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram384_left 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram385_left : Option (Grid 12) := box27034_0_gram385_leftRows.map Grid.ofRows
private theorem box27034_0_gram385_left_eq : splitChild? row27034Orientation.signs box27034_0_gram384_left 0 0 0 11 (132332135578759) false = box27034_0_gram385_left := by decide +kernel

private def box27034_0_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram384_left 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram385_right : Option (Grid 12) := box27034_0_gram385_rightRows.map Grid.ofRows
private theorem box27034_0_gram385_right_eq : splitChild? row27034Orientation.signs box27034_0_gram384_left 0 0 0 11 (132332135578759) true = box27034_0_gram385_right := by decide +kernel

private def box27034_0_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram385_left.bind (run row27034Orientation.signs 18 0x32616341324161b021b063403240b1406320b1204210321042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_0_gram386_run0 : Option (Grid 12) := box27034_0_gram386_run0Rows.map Grid.ofRows
private theorem box27034_0_gram386_run0_eq : (box27034_0_gram385_left.bind (run row27034Orientation.signs 18 0x32616341324161b021b063403240b1406320b1204210321042b621b0b460b260b430b130)) = box27034_0_gram386_run0 := by decide +kernel

private theorem box27034_0_gram386_run : box27034_0_gram385_left.bind (run row27034Orientation.signs 18 0x32616341324161b021b063403240b1406320b1204210321042b621b0b460b260b430b130) = box27034_0_gram386_run0 :=
  box27034_0_gram386_run0_eq

def box27034_0_gram386 : Tree 12 := .close 18 0x32616341324161b021b063403240b1406320b1204210321042b621b0b460b260b430b130
private theorem box27034_0_gram386_checked : box27034_0_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram385_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram386_run (by decide +kernel)

private def box27034_0_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram385_right.bind (run row27034Orientation.signs 23 0x4032326163413241423161b021b063403240b1406320b2104210321042b6b14321b0b460b260b430b130b120b310))).map Grid.toRows)
private def box27034_0_gram387_run0 : Option (Grid 12) := box27034_0_gram387_run0Rows.map Grid.ofRows
private theorem box27034_0_gram387_run0_eq : (box27034_0_gram385_right.bind (run row27034Orientation.signs 23 0x4032326163413241423161b021b063403240b1406320b2104210321042b6b14321b0b460b260b430b130b120b310)) = box27034_0_gram387_run0 := by decide +kernel

private theorem box27034_0_gram387_run : box27034_0_gram385_right.bind (run row27034Orientation.signs 23 0x4032326163413241423161b021b063403240b1406320b2104210321042b6b14321b0b460b260b430b130b120b310) = box27034_0_gram387_run0 :=
  box27034_0_gram387_run0_eq

def box27034_0_gram387 : Tree 12 := .close 23 0x4032326163413241423161b021b063403240b1406320b2104210321042b6b14321b0b460b260b430b130b120b310
private theorem box27034_0_gram387_checked : box27034_0_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram385_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram387_run (by decide +kernel)

def box27034_0_gram385 : Tree 12 := .split 0 0x0 0 11 (132332135578759) box27034_0_gram386 box27034_0_gram387
private theorem box27034_0_gram385_checked : box27034_0_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram384_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram385_run box27034_0_gram385_left_eq box27034_0_gram385_right_eq box27034_0_gram386_checked box27034_0_gram387_checked

private def box27034_0_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram384_right.bind (run row27034Orientation.signs 8 0x643161b06340b14063106143b4606340))).map Grid.toRows)
private def box27034_0_gram388_run0 : Option (Grid 12) := box27034_0_gram388_run0Rows.map Grid.ofRows
private theorem box27034_0_gram388_run0_eq : (box27034_0_gram384_right.bind (run row27034Orientation.signs 8 0x643161b06340b14063106143b4606340)) = box27034_0_gram388_run0 := by decide +kernel

private theorem box27034_0_gram388_run : box27034_0_gram384_right.bind (run row27034Orientation.signs 8 0x643161b06340b14063106143b4606340) = box27034_0_gram388_run0 :=
  box27034_0_gram388_run0_eq

def box27034_0_gram388 : Tree 12 := .close 8 0x643161b06340b14063106143b4606340
private theorem box27034_0_gram388_checked : box27034_0_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram384_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram388_run (by decide +kernel)

def box27034_0_gram384 : Tree 12 := .split 2 0x6320b260 4 6 (-61246738316794) box27034_0_gram385 box27034_0_gram388
private theorem box27034_0_gram384_checked : box27034_0_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram383_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram384_run box27034_0_gram384_left_eq box27034_0_gram384_right_eq box27034_0_gram385_checked box27034_0_gram388_checked

private def box27034_0_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram383_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_0_gram389_run0 : Option (Grid 12) := box27034_0_gram389_run0Rows.map Grid.ofRows
private theorem box27034_0_gram389_run0_eq : (box27034_0_gram383_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_0_gram389_run0 := by decide +kernel

private theorem box27034_0_gram389_run : box27034_0_gram383_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_0_gram389_run0 :=
  box27034_0_gram389_run0_eq

private def box27034_0_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram389_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram389_left : Option (Grid 12) := box27034_0_gram389_leftRows.map Grid.ofRows
private theorem box27034_0_gram389_left_eq : splitChild? row27034Orientation.signs box27034_0_gram389_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram389_left := by decide +kernel

private def box27034_0_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram389_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram389_right : Option (Grid 12) := box27034_0_gram389_rightRows.map Grid.ofRows
private theorem box27034_0_gram389_right_eq : splitChild? row27034Orientation.signs box27034_0_gram389_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram389_right := by decide +kernel

private def box27034_0_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram389_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_0_gram390_run0 : Option (Grid 12) := box27034_0_gram390_run0Rows.map Grid.ofRows
private theorem box27034_0_gram390_run0_eq : (box27034_0_gram389_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_0_gram390_run0 := by decide +kernel

private theorem box27034_0_gram390_run : box27034_0_gram389_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_0_gram390_run0 :=
  box27034_0_gram390_run0_eq

private def box27034_0_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram390_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram390_left : Option (Grid 12) := box27034_0_gram390_leftRows.map Grid.ofRows
private theorem box27034_0_gram390_left_eq : splitChild? row27034Orientation.signs box27034_0_gram390_run0 0 0 0 11 (132332135578759) false = box27034_0_gram390_left := by decide +kernel

private def box27034_0_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram390_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram390_right : Option (Grid 12) := box27034_0_gram390_rightRows.map Grid.ofRows
private theorem box27034_0_gram390_right_eq : splitChild? row27034Orientation.signs box27034_0_gram390_run0 0 0 0 11 (132332135578759) true = box27034_0_gram390_right := by decide +kernel

private def box27034_0_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram390_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_0_gram391_run0 : Option (Grid 12) := box27034_0_gram391_run0Rows.map Grid.ofRows
private theorem box27034_0_gram391_run0_eq : (box27034_0_gram390_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_0_gram391_run0 := by decide +kernel

private theorem box27034_0_gram391_run : box27034_0_gram390_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_0_gram391_run0 :=
  box27034_0_gram391_run0_eq

private def box27034_0_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram391_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram391_left : Option (Grid 12) := box27034_0_gram391_leftRows.map Grid.ofRows
private theorem box27034_0_gram391_left_eq : splitChild? row27034Orientation.signs box27034_0_gram391_run0 0 0 0 6 (180338888924004) false = box27034_0_gram391_left := by decide +kernel

private def box27034_0_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram391_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram391_right : Option (Grid 12) := box27034_0_gram391_rightRows.map Grid.ofRows
private theorem box27034_0_gram391_right_eq : splitChild? row27034Orientation.signs box27034_0_gram391_run0 0 0 0 6 (180338888924004) true = box27034_0_gram391_right := by decide +kernel

private def box27034_0_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram391_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_0_gram392_run0 : Option (Grid 12) := box27034_0_gram392_run0Rows.map Grid.ofRows
private theorem box27034_0_gram392_run0_eq : (box27034_0_gram391_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310)) = box27034_0_gram392_run0 := by decide +kernel

private theorem box27034_0_gram392_run : box27034_0_gram391_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310) = box27034_0_gram392_run0 :=
  box27034_0_gram392_run0_eq

def box27034_0_gram392 : Tree 12 := .close 12 0x6420429692b3b963b32121b0b2604260b160634061406310
private theorem box27034_0_gram392_checked : box27034_0_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram391_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram392_run (by decide +kernel)

private def box27034_0_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram391_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_0_gram393_run0 : Option (Grid 12) := box27034_0_gram393_run0Rows.map Grid.ofRows
private theorem box27034_0_gram393_run0_eq : (box27034_0_gram391_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_0_gram393_run0 := by decide +kernel

private theorem box27034_0_gram393_run : box27034_0_gram391_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_0_gram393_run0 :=
  box27034_0_gram393_run0_eq

def box27034_0_gram393 : Tree 12 := .close 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_0_gram393_checked : box27034_0_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram391_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram393_run (by decide +kernel)

def box27034_0_gram391 : Tree 12 := .split 4 0x4231321021b0b260 0 6 (180338888924004) box27034_0_gram392 box27034_0_gram393
private theorem box27034_0_gram391_checked : box27034_0_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram390_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram391_run box27034_0_gram391_left_eq box27034_0_gram391_right_eq box27034_0_gram392_checked box27034_0_gram393_checked

private def box27034_0_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram390_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120))).map Grid.toRows)
private def box27034_0_gram394_run0 : Option (Grid 12) := box27034_0_gram394_run0Rows.map Grid.ofRows
private theorem box27034_0_gram394_run0_eq : (box27034_0_gram390_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120)) = box27034_0_gram394_run0 := by decide +kernel

private theorem box27034_0_gram394_run : box27034_0_gram390_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120) = box27034_0_gram394_run0 :=
  box27034_0_gram394_run0_eq

private def box27034_0_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram394_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram394_left : Option (Grid 12) := box27034_0_gram394_leftRows.map Grid.ofRows
private theorem box27034_0_gram394_left_eq : splitChild? row27034Orientation.signs box27034_0_gram394_run0 0 0 0 6 (180338888924004) false = box27034_0_gram394_left := by decide +kernel

private def box27034_0_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram394_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram394_right : Option (Grid 12) := box27034_0_gram394_rightRows.map Grid.ofRows
private theorem box27034_0_gram394_right_eq : splitChild? row27034Orientation.signs box27034_0_gram394_run0 0 0 0 6 (180338888924004) true = box27034_0_gram394_right := by decide +kernel

private def box27034_0_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram394_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_0_gram395_run0 : Option (Grid 12) := box27034_0_gram395_run0Rows.map Grid.ofRows
private theorem box27034_0_gram395_run0_eq : (box27034_0_gram394_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_0_gram395_run0 := by decide +kernel

private theorem box27034_0_gram395_run : box27034_0_gram394_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_0_gram395_run0 :=
  box27034_0_gram395_run0_eq

def box27034_0_gram395 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_0_gram395_checked : box27034_0_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram395_run (by decide +kernel)

private def box27034_0_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram394_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120))).map Grid.toRows)
private def box27034_0_gram396_run0 : Option (Grid 12) := box27034_0_gram396_run0Rows.map Grid.ofRows
private theorem box27034_0_gram396_run0_eq : (box27034_0_gram394_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120)) = box27034_0_gram396_run0 := by decide +kernel

private theorem box27034_0_gram396_run : box27034_0_gram394_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120) = box27034_0_gram396_run0 :=
  box27034_0_gram396_run0_eq

def box27034_0_gram396 : Tree 12 := .close 5 0xb064b431b16061406120
private theorem box27034_0_gram396_checked : box27034_0_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram396_run (by decide +kernel)

def box27034_0_gram394 : Tree 12 := .split 4 0xb310b430b130b120 0 6 (180338888924004) box27034_0_gram395 box27034_0_gram396
private theorem box27034_0_gram394_checked : box27034_0_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram390_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram394_run box27034_0_gram394_left_eq box27034_0_gram394_right_eq box27034_0_gram395_checked box27034_0_gram396_checked

def box27034_0_gram390 : Tree 12 := .split 2 0x93646340 0 11 (132332135578759) box27034_0_gram391 box27034_0_gram394
private theorem box27034_0_gram390_checked : box27034_0_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram390_run box27034_0_gram390_left_eq box27034_0_gram390_right_eq box27034_0_gram391_checked box27034_0_gram394_checked

private def box27034_0_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram389_right.bind (run row27034Orientation.signs 8 0x432121b042603240b140214042b6b460))).map Grid.toRows)
private def box27034_0_gram397_run0 : Option (Grid 12) := box27034_0_gram397_run0Rows.map Grid.ofRows
private theorem box27034_0_gram397_run0_eq : (box27034_0_gram389_right.bind (run row27034Orientation.signs 8 0x432121b042603240b140214042b6b460)) = box27034_0_gram397_run0 := by decide +kernel

private theorem box27034_0_gram397_run : box27034_0_gram389_right.bind (run row27034Orientation.signs 8 0x432121b042603240b140214042b6b460) = box27034_0_gram397_run0 :=
  box27034_0_gram397_run0_eq

def box27034_0_gram397 : Tree 12 := .close 8 0x432121b042603240b140214042b6b460
private theorem box27034_0_gram397_checked : box27034_0_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram389_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram397_run (by decide +kernel)

def box27034_0_gram389 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-61246738316794) box27034_0_gram390 box27034_0_gram397
private theorem box27034_0_gram389_checked : box27034_0_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram383_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram389_run box27034_0_gram389_left_eq box27034_0_gram389_right_eq box27034_0_gram390_checked box27034_0_gram397_checked

def box27034_0_gram383 : Tree 12 := .split 1 0xb430 0 6 (156520458802562) box27034_0_gram384 box27034_0_gram389
private theorem box27034_0_gram383_checked : box27034_0_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram382_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram383_run box27034_0_gram383_left_eq box27034_0_gram383_right_eq box27034_0_gram384_checked box27034_0_gram389_checked

private def box27034_0_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram382_right.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_0_gram398_run0 : Option (Grid 12) := box27034_0_gram398_run0Rows.map Grid.ofRows
private theorem box27034_0_gram398_run0_eq : (box27034_0_gram382_right.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_0_gram398_run0 := by decide +kernel

private theorem box27034_0_gram398_run : box27034_0_gram382_right.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_0_gram398_run0 :=
  box27034_0_gram398_run0_eq

private def box27034_0_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram398_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram398_left : Option (Grid 12) := box27034_0_gram398_leftRows.map Grid.ofRows
private theorem box27034_0_gram398_left_eq : splitChild? row27034Orientation.signs box27034_0_gram398_run0 0 0 0 6 (156520458802562) false = box27034_0_gram398_left := by decide +kernel

private def box27034_0_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram398_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram398_right : Option (Grid 12) := box27034_0_gram398_rightRows.map Grid.ofRows
private theorem box27034_0_gram398_right_eq : splitChild? row27034Orientation.signs box27034_0_gram398_run0 0 0 0 6 (156520458802562) true = box27034_0_gram398_right := by decide +kernel

private def box27034_0_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram398_left.bind (run row27034Orientation.signs 6 0xb210b143b310b120b2606320))).map Grid.toRows)
private def box27034_0_gram399_run0 : Option (Grid 12) := box27034_0_gram399_run0Rows.map Grid.ofRows
private theorem box27034_0_gram399_run0_eq : (box27034_0_gram398_left.bind (run row27034Orientation.signs 6 0xb210b143b310b120b2606320)) = box27034_0_gram399_run0 := by decide +kernel

private theorem box27034_0_gram399_run : box27034_0_gram398_left.bind (run row27034Orientation.signs 6 0xb210b143b310b120b2606320) = box27034_0_gram399_run0 :=
  box27034_0_gram399_run0_eq

private def box27034_0_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram399_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram399_left : Option (Grid 12) := box27034_0_gram399_leftRows.map Grid.ofRows
private theorem box27034_0_gram399_left_eq : splitChild? row27034Orientation.signs box27034_0_gram399_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram399_left := by decide +kernel

private def box27034_0_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram399_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram399_right : Option (Grid 12) := box27034_0_gram399_rightRows.map Grid.ofRows
private theorem box27034_0_gram399_right_eq : splitChild? row27034Orientation.signs box27034_0_gram399_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram399_right := by decide +kernel

private def box27034_0_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram399_left.bind (run row27034Orientation.signs 6 0x423132402140426042b6b460))).map Grid.toRows)
private def box27034_0_gram400_run0 : Option (Grid 12) := box27034_0_gram400_run0Rows.map Grid.ofRows
private theorem box27034_0_gram400_run0_eq : (box27034_0_gram399_left.bind (run row27034Orientation.signs 6 0x423132402140426042b6b460)) = box27034_0_gram400_run0 := by decide +kernel

private theorem box27034_0_gram400_run : box27034_0_gram399_left.bind (run row27034Orientation.signs 6 0x423132402140426042b6b460) = box27034_0_gram400_run0 :=
  box27034_0_gram400_run0_eq

def box27034_0_gram400 : Tree 12 := .close 6 0x423132402140426042b6b460
private theorem box27034_0_gram400_checked : box27034_0_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram399_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram400_run (by decide +kernel)

private def box27034_0_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram399_right.bind (run row27034Orientation.signs 11 0x643161b0b1606340631063b4b463b1436143b4606340))).map Grid.toRows)
private def box27034_0_gram401_run0 : Option (Grid 12) := box27034_0_gram401_run0Rows.map Grid.ofRows
private theorem box27034_0_gram401_run0_eq : (box27034_0_gram399_right.bind (run row27034Orientation.signs 11 0x643161b0b1606340631063b4b463b1436143b4606340)) = box27034_0_gram401_run0 := by decide +kernel

private theorem box27034_0_gram401_run : box27034_0_gram399_right.bind (run row27034Orientation.signs 11 0x643161b0b1606340631063b4b463b1436143b4606340) = box27034_0_gram401_run0 :=
  box27034_0_gram401_run0_eq

def box27034_0_gram401 : Tree 12 := .close 11 0x643161b0b1606340631063b4b463b1436143b4606340
private theorem box27034_0_gram401_checked : box27034_0_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram399_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram401_run (by decide +kernel)

def box27034_0_gram399 : Tree 12 := .split 6 0xb210b143b310b120b2606320 4 6 (-61246738316794) box27034_0_gram400 box27034_0_gram401
private theorem box27034_0_gram399_checked : box27034_0_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram398_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram399_run box27034_0_gram399_left_eq box27034_0_gram399_right_eq box27034_0_gram400_checked box27034_0_gram401_checked

private def box27034_0_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram398_right.bind (run row27034Orientation.signs 31 0x432121b021404230b120b210321042b6b46021406420421042b621606420b210421042b6b14361b02160b410b310b210b14361b0b120b310b260b1606120))).map Grid.toRows)
private def box27034_0_gram402_run0 : Option (Grid 12) := box27034_0_gram402_run0Rows.map Grid.ofRows
private theorem box27034_0_gram402_run0_eq : (box27034_0_gram398_right.bind (run row27034Orientation.signs 31 0x432121b021404230b120b210321042b6b46021406420421042b621606420b210421042b6b14361b02160b410b310b210b14361b0b120b310b260b1606120)) = box27034_0_gram402_run0 := by decide +kernel

private theorem box27034_0_gram402_run : box27034_0_gram398_right.bind (run row27034Orientation.signs 31 0x432121b021404230b120b210321042b6b46021406420421042b621606420b210421042b6b14361b02160b410b310b210b14361b0b120b310b260b1606120) = box27034_0_gram402_run0 :=
  box27034_0_gram402_run0_eq

def box27034_0_gram402 : Tree 12 := .close 31 0x432121b021404230b120b210321042b6b46021406420421042b621606420b210421042b6b14361b02160b410b310b210b14361b0b120b310b260b1606120
private theorem box27034_0_gram402_checked : box27034_0_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram398_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram402_run (by decide +kernel)

def box27034_0_gram398 : Tree 12 := .split 2 0xb430b130 0 6 (156520458802562) box27034_0_gram399 box27034_0_gram402
private theorem box27034_0_gram398_checked : box27034_0_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram382_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram398_run box27034_0_gram398_left_eq box27034_0_gram398_right_eq box27034_0_gram399_checked box27034_0_gram402_checked

def box27034_0_gram382 : Tree 12 := .split 0 0x0 0 11 (156273863400988) box27034_0_gram383 box27034_0_gram398
private theorem box27034_0_gram382_checked : box27034_0_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram382_run box27034_0_gram382_left_eq box27034_0_gram382_right_eq box27034_0_gram383_checked box27034_0_gram398_checked

def box27034_0_gram344 : Tree 12 := .split 1 0x6120 4 6 (-108883598559678) box27034_0_gram345 box27034_0_gram382
theorem box27034_0_gram344_checked : box27034_0_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram280_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram344_run box27034_0_gram344_left_eq box27034_0_gram344_right_eq box27034_0_gram345_checked box27034_0_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

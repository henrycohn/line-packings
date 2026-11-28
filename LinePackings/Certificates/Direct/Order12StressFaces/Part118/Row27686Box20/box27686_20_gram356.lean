module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram355_left.bind (run row27686Orientation.signs 2 0x75a371a3))).map Grid.toRows)
private def box27686_20_gram356_run0 : Option (Grid 12) := box27686_20_gram356_run0Rows.map Grid.ofRows
private theorem box27686_20_gram356_run0_eq : (box27686_20_gram355_left.bind (run row27686Orientation.signs 2 0x75a371a3)) = box27686_20_gram356_run0 := by decide +kernel

private theorem box27686_20_gram356_run : box27686_20_gram355_left.bind (run row27686Orientation.signs 2 0x75a371a3) = box27686_20_gram356_run0 :=
  box27686_20_gram356_run0_eq

private def box27686_20_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram356_run0 0 0 1 10 (158682557305186) false).map Grid.toRows)
private def box27686_20_gram356_left : Option (Grid 12) := box27686_20_gram356_leftRows.map Grid.ofRows
private theorem box27686_20_gram356_left_eq : splitChild? row27686Orientation.signs box27686_20_gram356_run0 0 0 1 10 (158682557305186) false = box27686_20_gram356_left := by decide +kernel

private def box27686_20_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram356_run0 0 0 1 10 (158682557305186) true).map Grid.toRows)
private def box27686_20_gram356_right : Option (Grid 12) := box27686_20_gram356_rightRows.map Grid.ofRows
private theorem box27686_20_gram356_right_eq : splitChild? row27686Orientation.signs box27686_20_gram356_run0 0 0 1 10 (158682557305186) true = box27686_20_gram356_right := by decide +kernel

private theorem box27686_20_gram357_run : box27686_20_gram356_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram356_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram356_left

private def box27686_20_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram356_left 0 0 1 7 (-75489124887183) false).map Grid.toRows)
private def box27686_20_gram357_left : Option (Grid 12) := box27686_20_gram357_leftRows.map Grid.ofRows
private theorem box27686_20_gram357_left_eq : splitChild? row27686Orientation.signs box27686_20_gram356_left 0 0 1 7 (-75489124887183) false = box27686_20_gram357_left := by decide +kernel

private def box27686_20_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram356_left 0 0 1 7 (-75489124887183) true).map Grid.toRows)
private def box27686_20_gram357_right : Option (Grid 12) := box27686_20_gram357_rightRows.map Grid.ofRows
private theorem box27686_20_gram357_right_eq : splitChild? row27686Orientation.signs box27686_20_gram356_left 0 0 1 7 (-75489124887183) true = box27686_20_gram357_right := by decide +kernel

private def box27686_20_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram357_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram358_run0 : Option (Grid 12) := box27686_20_gram358_run0Rows.map Grid.ofRows
private theorem box27686_20_gram358_run0_eq : (box27686_20_gram357_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471)) = box27686_20_gram358_run0 := by decide +kernel

private theorem box27686_20_gram358_run : box27686_20_gram357_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471) = box27686_20_gram358_run0 :=
  box27686_20_gram358_run0_eq

private def box27686_20_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram358_run0 0 0 1 10 (137359448408982) false).map Grid.toRows)
private def box27686_20_gram358_left : Option (Grid 12) := box27686_20_gram358_leftRows.map Grid.ofRows
private theorem box27686_20_gram358_left_eq : splitChild? row27686Orientation.signs box27686_20_gram358_run0 0 0 1 10 (137359448408982) false = box27686_20_gram358_left := by decide +kernel

private def box27686_20_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram358_run0 0 0 1 10 (137359448408982) true).map Grid.toRows)
private def box27686_20_gram358_right : Option (Grid 12) := box27686_20_gram358_rightRows.map Grid.ofRows
private theorem box27686_20_gram358_right_eq : splitChild? row27686Orientation.signs box27686_20_gram358_run0 0 0 1 10 (137359448408982) true = box27686_20_gram358_right := by decide +kernel

private theorem box27686_20_gram359_run : box27686_20_gram358_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram358_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram358_left

private def box27686_20_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram358_left 0 0 1 7 (-95762732199981) false).map Grid.toRows)
private def box27686_20_gram359_left : Option (Grid 12) := box27686_20_gram359_leftRows.map Grid.ofRows
private theorem box27686_20_gram359_left_eq : splitChild? row27686Orientation.signs box27686_20_gram358_left 0 0 1 7 (-95762732199981) false = box27686_20_gram359_left := by decide +kernel

private def box27686_20_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram358_left 0 0 1 7 (-95762732199981) true).map Grid.toRows)
private def box27686_20_gram359_right : Option (Grid 12) := box27686_20_gram359_rightRows.map Grid.ofRows
private theorem box27686_20_gram359_right_eq : splitChild? row27686Orientation.signs box27686_20_gram358_left 0 0 1 7 (-95762732199981) true = box27686_20_gram359_right := by decide +kernel

private def box27686_20_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram359_left.bind (run row27686Orientation.signs 15 0x9740849380918471983184317031403187a39143a471a371437197417341))).map Grid.toRows)
private def box27686_20_gram360_run0 : Option (Grid 12) := box27686_20_gram360_run0Rows.map Grid.ofRows
private theorem box27686_20_gram360_run0_eq : (box27686_20_gram359_left.bind (run row27686Orientation.signs 15 0x9740849380918471983184317031403187a39143a471a371437197417341)) = box27686_20_gram360_run0 := by decide +kernel

private theorem box27686_20_gram360_run : box27686_20_gram359_left.bind (run row27686Orientation.signs 15 0x9740849380918471983184317031403187a39143a471a371437197417341) = box27686_20_gram360_run0 :=
  box27686_20_gram360_run0_eq

private def box27686_20_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram360_run0 0 0 1 10 (126697893960880) false).map Grid.toRows)
private def box27686_20_gram360_left : Option (Grid 12) := box27686_20_gram360_leftRows.map Grid.ofRows
private theorem box27686_20_gram360_left_eq : splitChild? row27686Orientation.signs box27686_20_gram360_run0 0 0 1 10 (126697893960880) false = box27686_20_gram360_left := by decide +kernel

private def box27686_20_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram360_run0 0 0 1 10 (126697893960880) true).map Grid.toRows)
private def box27686_20_gram360_right : Option (Grid 12) := box27686_20_gram360_rightRows.map Grid.ofRows
private theorem box27686_20_gram360_right_eq : splitChild? row27686Orientation.signs box27686_20_gram360_run0 0 0 1 10 (126697893960880) true = box27686_20_gram360_right := by decide +kernel

private def box27686_20_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram360_left.bind (run row27686Orientation.signs 8 0x73a88793a341984080a3a471a341a041))).map Grid.toRows)
private def box27686_20_gram361_run0 : Option (Grid 12) := box27686_20_gram361_run0Rows.map Grid.ofRows
private theorem box27686_20_gram361_run0_eq : (box27686_20_gram360_left.bind (run row27686Orientation.signs 8 0x73a88793a341984080a3a471a341a041)) = box27686_20_gram361_run0 := by decide +kernel

private theorem box27686_20_gram361_run : box27686_20_gram360_left.bind (run row27686Orientation.signs 8 0x73a88793a341984080a3a471a341a041) = box27686_20_gram361_run0 :=
  box27686_20_gram361_run0_eq

def box27686_20_gram361 : Tree 12 := .close 8 0x73a88793a341984080a3a471a341a041
private theorem box27686_20_gram361_checked : box27686_20_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram361_run (by decide +kernel)

private theorem box27686_20_gram362_run : box27686_20_gram360_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram360_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram360_right

private def box27686_20_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram360_right 0 0 1 7 (-105899535856380) false).map Grid.toRows)
private def box27686_20_gram362_left : Option (Grid 12) := box27686_20_gram362_leftRows.map Grid.ofRows
private theorem box27686_20_gram362_left_eq : splitChild? row27686Orientation.signs box27686_20_gram360_right 0 0 1 7 (-105899535856380) false = box27686_20_gram362_left := by decide +kernel

private def box27686_20_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram360_right 0 0 1 7 (-105899535856380) true).map Grid.toRows)
private def box27686_20_gram362_right : Option (Grid 12) := box27686_20_gram362_rightRows.map Grid.ofRows
private theorem box27686_20_gram362_right_eq : splitChild? row27686Orientation.signs box27686_20_gram360_right 0 0 1 7 (-105899535856380) true = box27686_20_gram362_right := by decide +kernel

private def box27686_20_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram362_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_20_gram363_run0 : Option (Grid 12) := box27686_20_gram363_run0Rows.map Grid.ofRows
private theorem box27686_20_gram363_run0_eq : (box27686_20_gram362_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_20_gram363_run0 := by decide +kernel

private theorem box27686_20_gram363_run : box27686_20_gram362_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_20_gram363_run0 :=
  box27686_20_gram363_run0_eq

def box27686_20_gram363 : Tree 12 := .close 2 0x71434371
private theorem box27686_20_gram363_checked : box27686_20_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram363_run (by decide +kernel)

private def box27686_20_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram362_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_20_gram364_run0 : Option (Grid 12) := box27686_20_gram364_run0Rows.map Grid.ofRows
private theorem box27686_20_gram364_run0_eq : (box27686_20_gram362_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_20_gram364_run0 := by decide +kernel

private theorem box27686_20_gram364_run : box27686_20_gram362_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_20_gram364_run0 :=
  box27686_20_gram364_run0_eq

def box27686_20_gram364 : Tree 12 := .close 2 0x71434371
private theorem box27686_20_gram364_checked : box27686_20_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram362_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram364_run (by decide +kernel)

def box27686_20_gram362 : Tree 12 := .split 0 0x0 1 7 (-105899535856380) box27686_20_gram363 box27686_20_gram364
private theorem box27686_20_gram362_checked : box27686_20_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram360_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram362_run box27686_20_gram362_left_eq box27686_20_gram362_right_eq box27686_20_gram363_checked box27686_20_gram364_checked

def box27686_20_gram360 : Tree 12 := .split 15 0x9740849380918471983184317031403187a39143a471a371437197417341 1 10 (126697893960880) box27686_20_gram361 box27686_20_gram362
private theorem box27686_20_gram360_checked : box27686_20_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram359_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram360_run box27686_20_gram360_left_eq box27686_20_gram360_right_eq box27686_20_gram361_checked box27686_20_gram362_checked

private def box27686_20_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram359_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_20_gram365_run0 : Option (Grid 12) := box27686_20_gram365_run0Rows.map Grid.ofRows
private theorem box27686_20_gram365_run0_eq : (box27686_20_gram359_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_20_gram365_run0 := by decide +kernel

private theorem box27686_20_gram365_run : box27686_20_gram359_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_20_gram365_run0 :=
  box27686_20_gram365_run0_eq

def box27686_20_gram365 : Tree 12 := .close 3 0x317443717341
private theorem box27686_20_gram365_checked : box27686_20_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram365_run (by decide +kernel)

def box27686_20_gram359 : Tree 12 := .split 0 0x0 1 7 (-95762732199981) box27686_20_gram360 box27686_20_gram365
private theorem box27686_20_gram359_checked : box27686_20_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram358_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram359_run box27686_20_gram359_left_eq box27686_20_gram359_right_eq box27686_20_gram360_checked box27686_20_gram365_checked

private def box27686_20_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram358_right.bind (run row27686Orientation.signs 2 0x75a1a931))).map Grid.toRows)
private def box27686_20_gram366_run0 : Option (Grid 12) := box27686_20_gram366_run0Rows.map Grid.ofRows
private theorem box27686_20_gram366_run0_eq : (box27686_20_gram358_right.bind (run row27686Orientation.signs 2 0x75a1a931)) = box27686_20_gram366_run0 := by decide +kernel

private theorem box27686_20_gram366_run : box27686_20_gram358_right.bind (run row27686Orientation.signs 2 0x75a1a931) = box27686_20_gram366_run0 :=
  box27686_20_gram366_run0_eq

private def box27686_20_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram366_run0 0 0 1 7 (-95762732199981) false).map Grid.toRows)
private def box27686_20_gram366_left : Option (Grid 12) := box27686_20_gram366_leftRows.map Grid.ofRows
private theorem box27686_20_gram366_left_eq : splitChild? row27686Orientation.signs box27686_20_gram366_run0 0 0 1 7 (-95762732199981) false = box27686_20_gram366_left := by decide +kernel

private def box27686_20_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram366_run0 0 0 1 7 (-95762732199981) true).map Grid.toRows)
private def box27686_20_gram366_right : Option (Grid 12) := box27686_20_gram366_rightRows.map Grid.ofRows
private theorem box27686_20_gram366_right_eq : splitChild? row27686Orientation.signs box27686_20_gram366_run0 0 0 1 7 (-95762732199981) true = box27686_20_gram366_right := by decide +kernel

private def box27686_20_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram366_left.bind (run row27686Orientation.signs 32 0x97319140a9b8b7a8908392738091ba81b7819731b198b1939140b39887939873917332709840974080a38493a07390438471a041983184317031403187a39143a471a3715371437197417341))).map Grid.toRows)
private def box27686_20_gram367_run0 : Option (Grid 12) := box27686_20_gram367_run0Rows.map Grid.ofRows
private theorem box27686_20_gram367_run0_eq : (box27686_20_gram366_left.bind (run row27686Orientation.signs 32 0x97319140a9b8b7a8908392738091ba81b7819731b198b1939140b39887939873917332709840974080a38493a07390438471a041983184317031403187a39143a471a3715371437197417341)) = box27686_20_gram367_run0 := by decide +kernel

private def box27686_20_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram367_run0.bind (run row27686Orientation.signs 6 0x97319140a9b8b7a890839273))).map Grid.toRows)
private def box27686_20_gram367_run32 : Option (Grid 12) := box27686_20_gram367_run32Rows.map Grid.ofRows
private theorem box27686_20_gram367_run32_eq : (box27686_20_gram367_run0.bind (run row27686Orientation.signs 6 0x97319140a9b8b7a890839273)) = box27686_20_gram367_run32 := by decide +kernel

private theorem box27686_20_gram367_run : box27686_20_gram366_left.bind (run row27686Orientation.signs 38 0x97319140a9b8b7a8908392738091ba81b7819731b198b1939140b39887939873917332709840974080a38493a07390438471a041983184317031403187a39143a471a3715371437197417341) = box27686_20_gram367_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x97319140a9b8b7a8908392738091ba81b7819731b198b1939140b39887939873917332709840974080a38493a07390438471a041983184317031403187a39143a471a3715371437197417341 box27686_20_gram367_run0_eq (box27686_20_gram367_run32_eq)

private def box27686_20_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram367_run32 0 0 1 10 (148021002857084) false).map Grid.toRows)
private def box27686_20_gram367_left : Option (Grid 12) := box27686_20_gram367_leftRows.map Grid.ofRows
private theorem box27686_20_gram367_left_eq : splitChild? row27686Orientation.signs box27686_20_gram367_run32 0 0 1 10 (148021002857084) false = box27686_20_gram367_left := by decide +kernel

private def box27686_20_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram367_run32 0 0 1 10 (148021002857084) true).map Grid.toRows)
private def box27686_20_gram367_right : Option (Grid 12) := box27686_20_gram367_rightRows.map Grid.ofRows
private theorem box27686_20_gram367_right_eq : splitChild? row27686Orientation.signs box27686_20_gram367_run32 0 0 1 10 (148021002857084) true = box27686_20_gram367_right := by decide +kernel

private theorem box27686_20_gram368_run : box27686_20_gram367_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram367_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram367_left

private def box27686_20_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram367_left 0 0 1 7 (-105899535856380) false).map Grid.toRows)
private def box27686_20_gram368_left : Option (Grid 12) := box27686_20_gram368_leftRows.map Grid.ofRows
private theorem box27686_20_gram368_left_eq : splitChild? row27686Orientation.signs box27686_20_gram367_left 0 0 1 7 (-105899535856380) false = box27686_20_gram368_left := by decide +kernel

private def box27686_20_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram367_left 0 0 1 7 (-105899535856380) true).map Grid.toRows)
private def box27686_20_gram368_right : Option (Grid 12) := box27686_20_gram368_rightRows.map Grid.ofRows
private theorem box27686_20_gram368_right_eq : splitChild? row27686Orientation.signs box27686_20_gram367_left 0 0 1 7 (-105899535856380) true = box27686_20_gram368_right := by decide +kernel

private def box27686_20_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram368_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_20_gram369_run0 : Option (Grid 12) := box27686_20_gram369_run0Rows.map Grid.ofRows
private theorem box27686_20_gram369_run0_eq : (box27686_20_gram368_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_20_gram369_run0 := by decide +kernel

private theorem box27686_20_gram369_run : box27686_20_gram368_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_20_gram369_run0 :=
  box27686_20_gram369_run0_eq

def box27686_20_gram369 : Tree 12 := .close 2 0x71434371
private theorem box27686_20_gram369_checked : box27686_20_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram368_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram369_run (by decide +kernel)

private def box27686_20_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram368_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_20_gram370_run0 : Option (Grid 12) := box27686_20_gram370_run0Rows.map Grid.ofRows
private theorem box27686_20_gram370_run0_eq : (box27686_20_gram368_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_20_gram370_run0 := by decide +kernel

private theorem box27686_20_gram370_run : box27686_20_gram368_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_20_gram370_run0 :=
  box27686_20_gram370_run0_eq

def box27686_20_gram370 : Tree 12 := .close 2 0x71434371
private theorem box27686_20_gram370_checked : box27686_20_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram370_run (by decide +kernel)

def box27686_20_gram368 : Tree 12 := .split 0 0x0 1 7 (-105899535856380) box27686_20_gram369 box27686_20_gram370
private theorem box27686_20_gram368_checked : box27686_20_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram368_run box27686_20_gram368_left_eq box27686_20_gram368_right_eq box27686_20_gram369_checked box27686_20_gram370_checked

private def box27686_20_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram367_right.bind (run row27686Orientation.signs 32 0x4173714343b9b375b793b573b732b7a8b375b265b573b792ba8192a0b398b198b26597a392a39873b573b792a041973192a09140a9b8b7a8b26587a392a390a3a973b573a273527375a1ba81a471a371a041))).map Grid.toRows)
private def box27686_20_gram371_run0 : Option (Grid 12) := box27686_20_gram371_run0Rows.map Grid.ofRows
private theorem box27686_20_gram371_run0_eq : (box27686_20_gram367_right.bind (run row27686Orientation.signs 32 0x4173714343b9b375b793b573b732b7a8b375b265b573b792ba8192a0b398b198b26597a392a39873b573b792a041973192a09140a9b8b7a8b26587a392a390a3a973b573a273527375a1ba81a471a371a041)) = box27686_20_gram371_run0 := by decide +kernel

private def box27686_20_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram371_run0.bind (run row27686Orientation.signs 9 0x4173714343b9b375b793b573b732b7a8b375))).map Grid.toRows)
private def box27686_20_gram371_run32 : Option (Grid 12) := box27686_20_gram371_run32Rows.map Grid.ofRows
private theorem box27686_20_gram371_run32_eq : (box27686_20_gram371_run0.bind (run row27686Orientation.signs 9 0x4173714343b9b375b793b573b732b7a8b375)) = box27686_20_gram371_run32 := by decide +kernel

private theorem box27686_20_gram371_run : box27686_20_gram367_right.bind (run row27686Orientation.signs 41 0x4173714343b9b375b793b573b732b7a8b375b265b573b792ba8192a0b398b198b26597a392a39873b573b792a041973192a09140a9b8b7a8b26587a392a390a3a973b573a273527375a1ba81a471a371a041) = box27686_20_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x4173714343b9b375b793b573b732b7a8b375b265b573b792ba8192a0b398b198b26597a392a39873b573b792a041973192a09140a9b8b7a8b26587a392a390a3a973b573a273527375a1ba81a471a371a041 box27686_20_gram371_run0_eq (box27686_20_gram371_run32_eq)

def box27686_20_gram371 : Tree 12 := .close 41 0x4173714343b9b375b793b573b732b7a8b375b265b573b792ba8192a0b398b198b26597a392a39873b573b792a041973192a09140a9b8b7a8b26587a392a390a3a973b573a273527375a1ba81a471a371a041
private theorem box27686_20_gram371_checked : box27686_20_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram371_run (by decide +kernel)

def box27686_20_gram367 : Tree 12 := .split 38 0x97319140a9b8b7a8908392738091ba81b7819731b198b1939140b39887939873917332709840974080a38493a07390438471a041983184317031403187a39143a471a3715371437197417341 1 10 (148021002857084) box27686_20_gram368 box27686_20_gram371
private theorem box27686_20_gram367_checked : box27686_20_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram367_run box27686_20_gram367_left_eq box27686_20_gram367_right_eq box27686_20_gram368_checked box27686_20_gram371_checked

private def box27686_20_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram366_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_20_gram372_run0 : Option (Grid 12) := box27686_20_gram372_run0Rows.map Grid.ofRows
private theorem box27686_20_gram372_run0_eq : (box27686_20_gram366_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_20_gram372_run0 := by decide +kernel

private theorem box27686_20_gram372_run : box27686_20_gram366_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_20_gram372_run0 :=
  box27686_20_gram372_run0_eq

def box27686_20_gram372 : Tree 12 := .close 3 0x317443717341
private theorem box27686_20_gram372_checked : box27686_20_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram372_run (by decide +kernel)

def box27686_20_gram366 : Tree 12 := .split 2 0x75a1a931 1 7 (-95762732199981) box27686_20_gram367 box27686_20_gram372
private theorem box27686_20_gram366_checked : box27686_20_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram366_run box27686_20_gram366_left_eq box27686_20_gram366_right_eq box27686_20_gram367_checked box27686_20_gram372_checked

def box27686_20_gram358 : Tree 12 := .split 7 0x914343717341437575a154a1a471 1 10 (137359448408982) box27686_20_gram359 box27686_20_gram366
private theorem box27686_20_gram358_checked : box27686_20_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram358_run box27686_20_gram358_left_eq box27686_20_gram358_right_eq box27686_20_gram359_checked box27686_20_gram366_checked

private def box27686_20_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram357_right.bind (run row27686Orientation.signs 7 0x2130327070323270a471a3717031))).map Grid.toRows)
private def box27686_20_gram373_run0 : Option (Grid 12) := box27686_20_gram373_run0Rows.map Grid.ofRows
private theorem box27686_20_gram373_run0_eq : (box27686_20_gram357_right.bind (run row27686Orientation.signs 7 0x2130327070323270a471a3717031)) = box27686_20_gram373_run0 := by decide +kernel

private theorem box27686_20_gram373_run : box27686_20_gram357_right.bind (run row27686Orientation.signs 7 0x2130327070323270a471a3717031) = box27686_20_gram373_run0 :=
  box27686_20_gram373_run0_eq

private def box27686_20_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram373_run0 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram373_left : Option (Grid 12) := box27686_20_gram373_leftRows.map Grid.ofRows
private theorem box27686_20_gram373_left_eq : splitChild? row27686Orientation.signs box27686_20_gram373_run0 0 0 3 7 (-53692747327481) false = box27686_20_gram373_left := by decide +kernel

private def box27686_20_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram373_run0 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram373_right : Option (Grid 12) := box27686_20_gram373_rightRows.map Grid.ofRows
private theorem box27686_20_gram373_right_eq : splitChild? row27686Orientation.signs box27686_20_gram373_run0 0 0 3 7 (-53692747327481) true = box27686_20_gram373_right := by decide +kernel

private def box27686_20_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram373_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_20_gram374_run0 : Option (Grid 12) := box27686_20_gram374_run0Rows.map Grid.ofRows
private theorem box27686_20_gram374_run0_eq : (box27686_20_gram373_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_20_gram374_run0 := by decide +kernel

private theorem box27686_20_gram374_run : box27686_20_gram373_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_20_gram374_run0 :=
  box27686_20_gram374_run0_eq

def box27686_20_gram374 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_20_gram374_checked : box27686_20_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram373_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram374_run (by decide +kernel)

private def box27686_20_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram373_right.bind (run row27686Orientation.signs 32 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a2735273217376539143605271327032a371537140317321632150212130321075a352a3a27321737132a3715371437173212130321075a32173713292302130321021732130321043a721733270))).map Grid.toRows)
private def box27686_20_gram375_run0 : Option (Grid 12) := box27686_20_gram375_run0Rows.map Grid.ofRows
private theorem box27686_20_gram375_run0_eq : (box27686_20_gram373_right.bind (run row27686Orientation.signs 32 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a2735273217376539143605271327032a371537140317321632150212130321075a352a3a27321737132a3715371437173212130321075a32173713292302130321021732130321043a721733270)) = box27686_20_gram375_run0 := by decide +kernel

private def box27686_20_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram375_run0.bind (run row27686Orientation.signs 32 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a273527321737653914360527132))).map Grid.toRows)
private def box27686_20_gram375_run32 : Option (Grid 12) := box27686_20_gram375_run32Rows.map Grid.ofRows
private theorem box27686_20_gram375_run32_eq : (box27686_20_gram375_run0.bind (run row27686Orientation.signs 32 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a273527321737653914360527132)) = box27686_20_gram375_run32 := by decide +kernel

private def box27686_20_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram375_run32.bind (run row27686Orientation.signs 20 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173))).map Grid.toRows)
private def box27686_20_gram375_run64 : Option (Grid 12) := box27686_20_gram375_run64Rows.map Grid.ofRows
private theorem box27686_20_gram375_run64_eq : (box27686_20_gram375_run32.bind (run row27686Orientation.signs 20 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173)) = box27686_20_gram375_run64 := by decide +kernel

private theorem box27686_20_gram375_run : box27686_20_gram373_right.bind (run row27686Orientation.signs 84 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a2735273217376539143605271327032a371537140317321632150212130321075a352a3a27321737132a3715371437173212130321075a32173713292302130321021732130321043a721733270) = box27686_20_gram375_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a2735273217376539143605271327032a371537140317321632150212130321075a352a3a27321737132a3715371437173212130321075a32173713292302130321021732130321043a721733270 box27686_20_gram375_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a273527321737653914360527132 box27686_20_gram375_run32_eq (box27686_20_gram375_run64_eq))

def box27686_20_gram375 : Tree 12 := .close 84 0x9753956296715371927176217321769061909740213096109210321070949174907475a352732173974391439043607261526052763271327032a371537143715071407197419731703173216321914021306320321075a352a3a2735273217376539143605271327032a371537140317321632150212130321075a352a3a27321737132a3715371437173212130321075a32173713292302130321021732130321043a721733270
private theorem box27686_20_gram375_checked : box27686_20_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram375_run (by decide +kernel)

def box27686_20_gram373 : Tree 12 := .split 7 0x2130327070323270a471a3717031 3 7 (-53692747327481) box27686_20_gram374 box27686_20_gram375
private theorem box27686_20_gram373_checked : box27686_20_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram373_run box27686_20_gram373_left_eq box27686_20_gram373_right_eq box27686_20_gram374_checked box27686_20_gram375_checked

def box27686_20_gram357 : Tree 12 := .split 0 0x0 1 7 (-75489124887183) box27686_20_gram358 box27686_20_gram373
private theorem box27686_20_gram357_checked : box27686_20_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram356_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram357_run box27686_20_gram357_left_eq box27686_20_gram357_right_eq box27686_20_gram358_checked box27686_20_gram373_checked

private def box27686_20_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram356_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_20_gram376_run0 : Option (Grid 12) := box27686_20_gram376_run0Rows.map Grid.ofRows
private theorem box27686_20_gram376_run0_eq : (box27686_20_gram356_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371)) = box27686_20_gram376_run0 := by decide +kernel

private theorem box27686_20_gram376_run : box27686_20_gram356_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371) = box27686_20_gram376_run0 :=
  box27686_20_gram376_run0_eq

def box27686_20_gram376 : Tree 12 := .close 9 0x714343717341437575a371a354a1a471a371
private theorem box27686_20_gram376_checked : box27686_20_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram376_run (by decide +kernel)

def box27686_20_gram356 : Tree 12 := .split 2 0x75a371a3 1 10 (158682557305186) box27686_20_gram357 box27686_20_gram376
theorem box27686_20_gram356_checked : box27686_20_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram355_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram356_run box27686_20_gram356_left_eq box27686_20_gram356_right_eq box27686_20_gram357_checked box27686_20_gram376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

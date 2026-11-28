module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram965_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram985_run0 : Option (Grid 11) := box17503_9_gram985_run0Rows.map Grid.ofRows
private theorem box17503_9_gram985_run0_eq : (box17503_9_gram965_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram985_run0 := by decide +kernel

private theorem box17503_9_gram985_run : box17503_9_gram965_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram985_run0 :=
  box17503_9_gram985_run0_eq

private def box17503_9_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_run0 0 0 8 10 (-47626367285480) false).map Grid.toRows)
private def box17503_9_gram985_left : Option (Grid 11) := box17503_9_gram985_leftRows.map Grid.ofRows
private theorem box17503_9_gram985_left_eq : splitChild? row17503Orientation.signs box17503_9_gram985_run0 0 0 8 10 (-47626367285480) false = box17503_9_gram985_left := by decide +kernel

private def box17503_9_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_run0 0 0 8 10 (-47626367285480) true).map Grid.toRows)
private def box17503_9_gram985_right : Option (Grid 11) := box17503_9_gram985_rightRows.map Grid.ofRows
private theorem box17503_9_gram985_right_eq : splitChild? row17503Orientation.signs box17503_9_gram985_run0 0 0 8 10 (-47626367285480) true = box17503_9_gram985_right := by decide +kernel

private theorem box17503_9_gram986_run : box17503_9_gram985_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram985_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram985_left

private def box17503_9_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_left 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram986_left : Option (Grid 11) := box17503_9_gram986_leftRows.map Grid.ofRows
private theorem box17503_9_gram986_left_eq : splitChild? row17503Orientation.signs box17503_9_gram985_left 0 0 1 8 (52178918559892) false = box17503_9_gram986_left := by decide +kernel

private def box17503_9_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_left 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram986_right : Option (Grid 11) := box17503_9_gram986_rightRows.map Grid.ofRows
private theorem box17503_9_gram986_right_eq : splitChild? row17503Orientation.signs box17503_9_gram985_left 0 0 1 8 (52178918559892) true = box17503_9_gram986_right := by decide +kernel

private def box17503_9_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram986_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_9_gram987_run0 : Option (Grid 11) := box17503_9_gram987_run0Rows.map Grid.ofRows
private theorem box17503_9_gram987_run0_eq : (box17503_9_gram986_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_9_gram987_run0 := by decide +kernel

private theorem box17503_9_gram987_run : box17503_9_gram986_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_9_gram987_run0 :=
  box17503_9_gram987_run0_eq

private def box17503_9_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram987_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram987_left : Option (Grid 11) := box17503_9_gram987_leftRows.map Grid.ofRows
private theorem box17503_9_gram987_left_eq : splitChild? row17503Orientation.signs box17503_9_gram987_run0 0 0 1 10 (173368048372834) false = box17503_9_gram987_left := by decide +kernel

private def box17503_9_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram987_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram987_right : Option (Grid 11) := box17503_9_gram987_rightRows.map Grid.ofRows
private theorem box17503_9_gram987_right_eq : splitChild? row17503Orientation.signs box17503_9_gram987_run0 0 0 1 10 (173368048372834) true = box17503_9_gram987_right := by decide +kernel

private def box17503_9_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram987_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081))).map Grid.toRows)
private def box17503_9_gram988_run0 : Option (Grid 11) := box17503_9_gram988_run0Rows.map Grid.ofRows
private theorem box17503_9_gram988_run0_eq : (box17503_9_gram987_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081)) = box17503_9_gram988_run0 := by decide +kernel

private theorem box17503_9_gram988_run : box17503_9_gram987_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081) = box17503_9_gram988_run0 :=
  box17503_9_gram988_run0_eq

def box17503_9_gram988 : Tree 11 := .close 5 0xa180a14080a140a1a081
private theorem box17503_9_gram988_checked : box17503_9_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram987_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram988_run (by decide +kernel)

private def box17503_9_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram987_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a31080a1a081a041a03140314310))).map Grid.toRows)
private def box17503_9_gram989_run0 : Option (Grid 11) := box17503_9_gram989_run0Rows.map Grid.ofRows
private theorem box17503_9_gram989_run0_eq : (box17503_9_gram987_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a31080a1a081a041a03140314310)) = box17503_9_gram989_run0 := by decide +kernel

private def box17503_9_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram989_run0.bind (run row17503Orientation.signs 3 0x8041403184a0))).map Grid.toRows)
private def box17503_9_gram989_run8 : Option (Grid 11) := box17503_9_gram989_run8Rows.map Grid.ofRows
private theorem box17503_9_gram989_run8_eq : (box17503_9_gram989_run0.bind (run row17503Orientation.signs 3 0x8041403184a0)) = box17503_9_gram989_run8 := by decide +kernel

private theorem box17503_9_gram989_run : box17503_9_gram987_right.bind (run row17503Orientation.signs 11 0x8041403184a043a0a31080a1a081a041a03140314310) = box17503_9_gram989_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8041403184a043a0a31080a1a081a041a03140314310 box17503_9_gram989_run0_eq (box17503_9_gram989_run8_eq)

def box17503_9_gram989 : Tree 11 := .close 11 0x8041403184a043a0a31080a1a081a041a03140314310
private theorem box17503_9_gram989_checked : box17503_9_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram989_run (by decide +kernel)

def box17503_9_gram987 : Tree 11 := .split 2 0x40314381 1 10 (173368048372834) box17503_9_gram988 box17503_9_gram989
private theorem box17503_9_gram987_checked : box17503_9_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram986_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram987_run box17503_9_gram987_left_eq box17503_9_gram987_right_eq box17503_9_gram988_checked box17503_9_gram989_checked

private def box17503_9_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram986_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram990_run0 : Option (Grid 11) := box17503_9_gram990_run0Rows.map Grid.ofRows
private theorem box17503_9_gram990_run0_eq : (box17503_9_gram986_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram990_run0 := by decide +kernel

private theorem box17503_9_gram990_run : box17503_9_gram986_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram990_run0 :=
  box17503_9_gram990_run0_eq

private def box17503_9_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram990_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram990_left : Option (Grid 11) := box17503_9_gram990_leftRows.map Grid.ofRows
private theorem box17503_9_gram990_left_eq : splitChild? row17503Orientation.signs box17503_9_gram990_run0 0 0 1 10 (173368048372834) false = box17503_9_gram990_left := by decide +kernel

private def box17503_9_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram990_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram990_right : Option (Grid 11) := box17503_9_gram990_rightRows.map Grid.ofRows
private theorem box17503_9_gram990_right_eq : splitChild? row17503Orientation.signs box17503_9_gram990_run0 0 0 1 10 (173368048372834) true = box17503_9_gram990_right := by decide +kernel

private def box17503_9_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram990_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram991_run0 : Option (Grid 11) := box17503_9_gram991_run0Rows.map Grid.ofRows
private theorem box17503_9_gram991_run0_eq : (box17503_9_gram990_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram991_run0 := by decide +kernel

private theorem box17503_9_gram991_run : box17503_9_gram990_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_9_gram991_run0 :=
  box17503_9_gram991_run0_eq

private def box17503_9_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram991_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram991_left : Option (Grid 11) := box17503_9_gram991_leftRows.map Grid.ofRows
private theorem box17503_9_gram991_left_eq : splitChild? row17503Orientation.signs box17503_9_gram991_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram991_left := by decide +kernel

private def box17503_9_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram991_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram991_right : Option (Grid 11) := box17503_9_gram991_rightRows.map Grid.ofRows
private theorem box17503_9_gram991_right_eq : splitChild? row17503Orientation.signs box17503_9_gram991_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram991_right := by decide +kernel

private theorem box17503_9_gram992_run : box17503_9_gram991_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram991_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram991_left

private def box17503_9_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram991_left 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram992_left : Option (Grid 11) := box17503_9_gram992_leftRows.map Grid.ofRows
private theorem box17503_9_gram992_left_eq : splitChild? row17503Orientation.signs box17503_9_gram991_left 0 0 1 8 (76568496231627) false = box17503_9_gram992_left := by decide +kernel

private def box17503_9_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram991_left 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram992_right : Option (Grid 11) := box17503_9_gram992_rightRows.map Grid.ofRows
private theorem box17503_9_gram992_right_eq : splitChild? row17503Orientation.signs box17503_9_gram991_left 0 0 1 8 (76568496231627) true = box17503_9_gram992_right := by decide +kernel

private def box17503_9_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram992_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_9_gram993_run0 : Option (Grid 11) := box17503_9_gram993_run0Rows.map Grid.ofRows
private theorem box17503_9_gram993_run0_eq : (box17503_9_gram992_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a840a1a0818031)) = box17503_9_gram993_run0 := by decide +kernel

private def box17503_9_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram993_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908443814081))).map Grid.toRows)
private def box17503_9_gram993_run8 : Option (Grid 11) := box17503_9_gram993_run8Rows.map Grid.ofRows
private theorem box17503_9_gram993_run8_eq : (box17503_9_gram993_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908443814081)) = box17503_9_gram993_run8 := by decide +kernel

private def box17503_9_gram993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram993_run8.bind (run row17503Orientation.signs 7 0x905292819081923182a032a021a0))).map Grid.toRows)
private def box17503_9_gram993_run16 : Option (Grid 11) := box17503_9_gram993_run16Rows.map Grid.ofRows
private theorem box17503_9_gram993_run16_eq : (box17503_9_gram993_run8.bind (run row17503Orientation.signs 7 0x905292819081923182a032a021a0)) = box17503_9_gram993_run16 := by decide +kernel

private theorem box17503_9_gram993_run : box17503_9_gram992_left.bind (run row17503Orientation.signs 23 0x905292819081923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a840a1a0818031) = box17503_9_gram993_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292819081923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a840a1a0818031 box17503_9_gram993_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292819081923182a032a021a09580a340a28593849184908443814081 box17503_9_gram993_run8_eq (box17503_9_gram993_run16_eq))

def box17503_9_gram993 : Tree 11 := .close 23 0x905292819081923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a840a1a0818031
private theorem box17503_9_gram993_checked : box17503_9_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram992_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram993_run (by decide +kernel)

private def box17503_9_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram992_right.bind (run row17503Orientation.signs 8 0x90844081904184a091a440a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram994_run0 : Option (Grid 11) := box17503_9_gram994_run0Rows.map Grid.ofRows
private theorem box17503_9_gram994_run0_eq : (box17503_9_gram992_right.bind (run row17503Orientation.signs 8 0x90844081904184a091a440a1a981a0818031)) = box17503_9_gram994_run0 := by decide +kernel

private def box17503_9_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram994_run0.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_9_gram994_run8 : Option (Grid 11) := box17503_9_gram994_run8Rows.map Grid.ofRows
private theorem box17503_9_gram994_run8_eq : (box17503_9_gram994_run0.bind (run row17503Orientation.signs 1 0x9084)) = box17503_9_gram994_run8 := by decide +kernel

private theorem box17503_9_gram994_run : box17503_9_gram992_right.bind (run row17503Orientation.signs 9 0x90844081904184a091a440a1a981a0818031) = box17503_9_gram994_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90844081904184a091a440a1a981a0818031 box17503_9_gram994_run0_eq (box17503_9_gram994_run8_eq)

private def box17503_9_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram994_run8 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram994_left : Option (Grid 11) := box17503_9_gram994_leftRows.map Grid.ofRows
private theorem box17503_9_gram994_left_eq : splitChild? row17503Orientation.signs box17503_9_gram994_run8 0 0 1 10 (160793880264098) false = box17503_9_gram994_left := by decide +kernel

private def box17503_9_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram994_run8 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram994_right : Option (Grid 11) := box17503_9_gram994_rightRows.map Grid.ofRows
private theorem box17503_9_gram994_right_eq : splitChild? row17503Orientation.signs box17503_9_gram994_run8 0 0 1 10 (160793880264098) true = box17503_9_gram994_right := by decide +kernel

private def box17503_9_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram994_left.bind (run row17503Orientation.signs 6 0x4310408184a0a25050a8a081))).map Grid.toRows)
private def box17503_9_gram995_run0 : Option (Grid 11) := box17503_9_gram995_run0Rows.map Grid.ofRows
private theorem box17503_9_gram995_run0_eq : (box17503_9_gram994_left.bind (run row17503Orientation.signs 6 0x4310408184a0a25050a8a081)) = box17503_9_gram995_run0 := by decide +kernel

private theorem box17503_9_gram995_run : box17503_9_gram994_left.bind (run row17503Orientation.signs 6 0x4310408184a0a25050a8a081) = box17503_9_gram995_run0 :=
  box17503_9_gram995_run0_eq

private def box17503_9_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram995_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram995_left : Option (Grid 11) := box17503_9_gram995_leftRows.map Grid.ofRows
private theorem box17503_9_gram995_left_eq : splitChild? row17503Orientation.signs box17503_9_gram995_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram995_left := by decide +kernel

private def box17503_9_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram995_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram995_right : Option (Grid 11) := box17503_9_gram995_rightRows.map Grid.ofRows
private theorem box17503_9_gram995_right_eq : splitChild? row17503Orientation.signs box17503_9_gram995_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram995_right := by decide +kernel

private def box17503_9_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram995_left.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a980a25050a882a59084408184a0))).map Grid.toRows)
private def box17503_9_gram996_run0 : Option (Grid 11) := box17503_9_gram996_run0Rows.map Grid.ofRows
private theorem box17503_9_gram996_run0_eq : (box17503_9_gram995_left.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a980a25050a882a59084408184a0)) = box17503_9_gram996_run0 := by decide +kernel

private def box17503_9_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram996_run0.bind (run row17503Orientation.signs 7 0xa291a98121a021a9a285918484a0))).map Grid.toRows)
private def box17503_9_gram996_run8 : Option (Grid 11) := box17503_9_gram996_run8Rows.map Grid.ofRows
private theorem box17503_9_gram996_run8_eq : (box17503_9_gram996_run0.bind (run row17503Orientation.signs 7 0xa291a98121a021a9a285918484a0)) = box17503_9_gram996_run8 := by decide +kernel

private theorem box17503_9_gram996_run : box17503_9_gram995_left.bind (run row17503Orientation.signs 15 0xa291a98121a021a9a285918484a082a0a980a25050a882a59084408184a0) = box17503_9_gram996_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa291a98121a021a9a285918484a082a0a980a25050a882a59084408184a0 box17503_9_gram996_run0_eq (box17503_9_gram996_run8_eq)

def box17503_9_gram996 : Tree 11 := .close 15 0xa291a98121a021a9a285918484a082a0a980a25050a882a59084408184a0
private theorem box17503_9_gram996_checked : box17503_9_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram995_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram996_run (by decide +kernel)

private def box17503_9_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram995_right.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a31050a8a285938491844381a08184a082a0))).map Grid.toRows)
private def box17503_9_gram997_run0 : Option (Grid 11) := box17503_9_gram997_run0Rows.map Grid.ofRows
private theorem box17503_9_gram997_run0_eq : (box17503_9_gram995_right.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a31050a8a285938491844381a08184a082a0)) = box17503_9_gram997_run0 := by decide +kernel

private def box17503_9_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram997_run0.bind (run row17503Orientation.signs 7 0x90529081923132a021a09580a310))).map Grid.toRows)
private def box17503_9_gram997_run8 : Option (Grid 11) := box17503_9_gram997_run8Rows.map Grid.ofRows
private theorem box17503_9_gram997_run8_eq : (box17503_9_gram997_run0.bind (run row17503Orientation.signs 7 0x90529081923132a021a09580a310)) = box17503_9_gram997_run8 := by decide +kernel

private theorem box17503_9_gram997_run : box17503_9_gram995_right.bind (run row17503Orientation.signs 15 0x90529081923132a021a09580a31050a8a285938491844381a08184a082a0) = box17503_9_gram997_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90529081923132a021a09580a31050a8a285938491844381a08184a082a0 box17503_9_gram997_run0_eq (box17503_9_gram997_run8_eq)

def box17503_9_gram997 : Tree 11 := .close 15 0x90529081923132a021a09580a31050a8a285938491844381a08184a082a0
private theorem box17503_9_gram997_checked : box17503_9_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram995_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram997_run (by decide +kernel)

def box17503_9_gram995 : Tree 11 := .split 6 0x4310408184a0a25050a8a081 8 10 (-85348871611687) box17503_9_gram996 box17503_9_gram997
private theorem box17503_9_gram995_checked : box17503_9_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram994_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram995_run box17503_9_gram995_left_eq box17503_9_gram995_right_eq box17503_9_gram996_checked box17503_9_gram997_checked

private def box17503_9_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram994_right.bind (run row17503Orientation.signs 8 0x90a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8a041))).map Grid.toRows)
private def box17503_9_gram998_run0 : Option (Grid 11) := box17503_9_gram998_run0Rows.map Grid.ofRows
private theorem box17503_9_gram998_run0_eq : (box17503_9_gram994_right.bind (run row17503Orientation.signs 8 0x90a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8a041)) = box17503_9_gram998_run0 := by decide +kernel

private def box17503_9_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram998_run0.bind (run row17503Orientation.signs 8 0x90a2905292a121a0a9809580a2859081))).map Grid.toRows)
private def box17503_9_gram998_run8 : Option (Grid 11) := box17503_9_gram998_run8Rows.map Grid.ofRows
private theorem box17503_9_gram998_run8_eq : (box17503_9_gram998_run0.bind (run row17503Orientation.signs 8 0x90a2905292a121a0a9809580a2859081)) = box17503_9_gram998_run8 := by decide +kernel

private theorem box17503_9_gram998_run : box17503_9_gram994_right.bind (run row17503Orientation.signs 16 0x90a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8a041) = box17503_9_gram998_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8a041 box17503_9_gram998_run0_eq (box17503_9_gram998_run8_eq)

def box17503_9_gram998 : Tree 11 := .close 16 0x90a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8a041
private theorem box17503_9_gram998_checked : box17503_9_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram998_run (by decide +kernel)

def box17503_9_gram994 : Tree 11 := .split 9 0x90844081904184a091a440a1a981a0818031 1 10 (160793880264098) box17503_9_gram995 box17503_9_gram998
private theorem box17503_9_gram994_checked : box17503_9_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram994_run box17503_9_gram994_left_eq box17503_9_gram994_right_eq box17503_9_gram995_checked box17503_9_gram998_checked

def box17503_9_gram992 : Tree 11 := .split 0 0x0 1 8 (76568496231627) box17503_9_gram993 box17503_9_gram994
private theorem box17503_9_gram992_checked : box17503_9_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram991_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram992_run box17503_9_gram992_left_eq box17503_9_gram992_right_eq box17503_9_gram993_checked box17503_9_gram994_checked

private def box17503_9_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram991_right.bind (run row17503Orientation.signs 8 0x4381403184a0431043818041403184a0431043818041403184a0431090414031438184a0431040a1a081))).map Grid.toRows)
private def box17503_9_gram999_run0 : Option (Grid 11) := box17503_9_gram999_run0Rows.map Grid.ofRows
private theorem box17503_9_gram999_run0_eq : (box17503_9_gram991_right.bind (run row17503Orientation.signs 8 0x4381403184a0431043818041403184a0431043818041403184a0431090414031438184a0431040a1a081)) = box17503_9_gram999_run0 := by decide +kernel

private def box17503_9_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram999_run0.bind (run row17503Orientation.signs 8 0x4381403184a0431043818041403184a0431043818041403184a0))).map Grid.toRows)
private def box17503_9_gram999_run8 : Option (Grid 11) := box17503_9_gram999_run8Rows.map Grid.ofRows
private theorem box17503_9_gram999_run8_eq : (box17503_9_gram999_run0.bind (run row17503Orientation.signs 8 0x4381403184a0431043818041403184a0431043818041403184a0)) = box17503_9_gram999_run8 := by decide +kernel

private def box17503_9_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram999_run8.bind (run row17503Orientation.signs 5 0x4381403184a043104381))).map Grid.toRows)
private def box17503_9_gram999_run16 : Option (Grid 11) := box17503_9_gram999_run16Rows.map Grid.ofRows
private theorem box17503_9_gram999_run16_eq : (box17503_9_gram999_run8.bind (run row17503Orientation.signs 5 0x4381403184a043104381)) = box17503_9_gram999_run16 := by decide +kernel

private theorem box17503_9_gram999_run : box17503_9_gram991_right.bind (run row17503Orientation.signs 21 0x4381403184a0431043818041403184a0431043818041403184a0431090414031438184a0431040a1a081) = box17503_9_gram999_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4381403184a0431043818041403184a0431043818041403184a0431090414031438184a0431040a1a081 box17503_9_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4381403184a0431043818041403184a0431043818041403184a0 box17503_9_gram999_run8_eq (box17503_9_gram999_run16_eq))

private def box17503_9_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram999_run16 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram999_left : Option (Grid 11) := box17503_9_gram999_leftRows.map Grid.ofRows
private theorem box17503_9_gram999_left_eq : splitChild? row17503Orientation.signs box17503_9_gram999_run16 0 0 1 8 (76568496231627) false = box17503_9_gram999_left := by decide +kernel

private def box17503_9_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram999_run16 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram999_right : Option (Grid 11) := box17503_9_gram999_rightRows.map Grid.ofRows
private theorem box17503_9_gram999_right_eq : splitChild? row17503Orientation.signs box17503_9_gram999_run16 0 0 1 8 (76568496231627) true = box17503_9_gram999_right := by decide +kernel

private def box17503_9_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram999_left.bind (run row17503Orientation.signs 6 0xa180a140a081a0418041a180))).map Grid.toRows)
private def box17503_9_gram1000_run0 : Option (Grid 11) := box17503_9_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1000_run0_eq : (box17503_9_gram999_left.bind (run row17503Orientation.signs 6 0xa180a140a081a0418041a180)) = box17503_9_gram1000_run0 := by decide +kernel

private theorem box17503_9_gram1000_run : box17503_9_gram999_left.bind (run row17503Orientation.signs 6 0xa180a140a081a0418041a180) = box17503_9_gram1000_run0 :=
  box17503_9_gram1000_run0_eq

def box17503_9_gram1000 : Tree 11 := .close 6 0xa180a140a081a0418041a180
private theorem box17503_9_gram1000_checked : box17503_9_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram999_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1000_run (by decide +kernel)

private def box17503_9_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram999_right.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0a250431050a84381a081803140314310))).map Grid.toRows)
private def box17503_9_gram1001_run0 : Option (Grid 11) := box17503_9_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1001_run0_eq : (box17503_9_gram999_right.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0a250431050a84381a081803140314310)) = box17503_9_gram1001_run0 := by decide +kernel

private def box17503_9_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1001_run0.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0))).map Grid.toRows)
private def box17503_9_gram1001_run8 : Option (Grid 11) := box17503_9_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1001_run8_eq : (box17503_9_gram1001_run0.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0)) = box17503_9_gram1001_run8 := by decide +kernel

private def box17503_9_gram1001_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1001_run8.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384))).map Grid.toRows)
private def box17503_9_gram1001_run16 : Option (Grid 11) := box17503_9_gram1001_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1001_run16_eq : (box17503_9_gram1001_run8.bind (run row17503Orientation.signs 8 0x9084905284319231403132a021a095804310a2859384)) = box17503_9_gram1001_run16 := by decide +kernel

private def box17503_9_gram1001_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1001_run16.bind (run row17503Orientation.signs 3 0x908490528431))).map Grid.toRows)
private def box17503_9_gram1001_run24 : Option (Grid 11) := box17503_9_gram1001_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1001_run24_eq : (box17503_9_gram1001_run16.bind (run row17503Orientation.signs 3 0x908490528431)) = box17503_9_gram1001_run24 := by decide +kernel

private theorem box17503_9_gram1001_run : box17503_9_gram999_right.bind (run row17503Orientation.signs 27 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0a250431050a84381a081803140314310) = box17503_9_gram1001_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0a250431050a84381a081803140314310 box17503_9_gram1001_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0 box17503_9_gram1001_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9084905284319231403132a021a095804310a2859384 box17503_9_gram1001_run16_eq (box17503_9_gram1001_run24_eq)))

def box17503_9_gram1001 : Tree 11 := .close 27 0x9084905284319231403132a021a095804310a2859384918490844381a3418431403184a082a0a250431050a84381a081803140314310
private theorem box17503_9_gram1001_checked : box17503_9_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram999_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1001_run (by decide +kernel)

def box17503_9_gram999 : Tree 11 := .split 21 0x4381403184a0431043818041403184a0431043818041403184a0431090414031438184a0431040a1a081 1 8 (76568496231627) box17503_9_gram1000 box17503_9_gram1001
private theorem box17503_9_gram999_checked : box17503_9_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram991_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram999_run box17503_9_gram999_left_eq box17503_9_gram999_right_eq box17503_9_gram1000_checked box17503_9_gram1001_checked

def box17503_9_gram991 : Tree 11 := .split 1 0x91a4 8 10 (-72774703502951) box17503_9_gram992 box17503_9_gram999
private theorem box17503_9_gram991_checked : box17503_9_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram990_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram991_run box17503_9_gram991_left_eq box17503_9_gram991_right_eq box17503_9_gram992_checked box17503_9_gram999_checked

private def box17503_9_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram990_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_9_gram1002_run0 : Option (Grid 11) := box17503_9_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1002_run0_eq : (box17503_9_gram990_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_9_gram1002_run0 := by decide +kernel

private theorem box17503_9_gram1002_run : box17503_9_gram990_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_9_gram1002_run0 :=
  box17503_9_gram1002_run0_eq

private def box17503_9_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1002_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram1002_left : Option (Grid 11) := box17503_9_gram1002_leftRows.map Grid.ofRows
private theorem box17503_9_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1002_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1002_left := by decide +kernel

private def box17503_9_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1002_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram1002_right : Option (Grid 11) := box17503_9_gram1002_rightRows.map Grid.ofRows
private theorem box17503_9_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1002_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1002_right := by decide +kernel

private theorem box17503_9_gram1003_run : box17503_9_gram1002_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1002_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1002_left

private def box17503_9_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1002_left 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram1003_left : Option (Grid 11) := box17503_9_gram1003_leftRows.map Grid.ofRows
private theorem box17503_9_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1002_left 0 0 1 8 (76568496231627) false = box17503_9_gram1003_left := by decide +kernel

private def box17503_9_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1002_left 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram1003_right : Option (Grid 11) := box17503_9_gram1003_rightRows.map Grid.ofRows
private theorem box17503_9_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1002_left 0 0 1 8 (76568496231627) true = box17503_9_gram1003_right := by decide +kernel

private def box17503_9_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1003_left.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250a31050a891a440a1a081708187318031))).map Grid.toRows)
private def box17503_9_gram1004_run0 : Option (Grid 11) := box17503_9_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run0_eq : (box17503_9_gram1003_left.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250a31050a891a440a1a081708187318031)) = box17503_9_gram1004_run0 := by decide +kernel

private def box17503_9_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1004_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250))).map Grid.toRows)
private def box17503_9_gram1004_run8 : Option (Grid 11) := box17503_9_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run8_eq : (box17503_9_gram1004_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250)) = box17503_9_gram1004_run8 := by decide +kernel

private def box17503_9_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1004_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a285))).map Grid.toRows)
private def box17503_9_gram1004_run16 : Option (Grid 11) := box17503_9_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run16_eq : (box17503_9_gram1004_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a285)) = box17503_9_gram1004_run16 := by decide +kernel

private def box17503_9_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1004_run16.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a981978193819081))).map Grid.toRows)
private def box17503_9_gram1004_run24 : Option (Grid 11) := box17503_9_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run24_eq : (box17503_9_gram1004_run16.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a981978193819081)) = box17503_9_gram1004_run24 := by decide +kernel

private def box17503_9_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1004_run24.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076))).map Grid.toRows)
private def box17503_9_gram1004_run32 : Option (Grid 11) := box17503_9_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run32_eq : (box17503_9_gram1004_run24.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076)) = box17503_9_gram1004_run32 := by decide +kernel

private def box17503_9_gram1004_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1004_run32.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a3418431))).map Grid.toRows)
private def box17503_9_gram1004_run40 : Option (Grid 11) := box17503_9_gram1004_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1004_run40_eq : (box17503_9_gram1004_run32.bind (run row17503Orientation.signs 8 0x219891a4829492a3a9439381a3418431)) = box17503_9_gram1004_run40 := by decide +kernel

private theorem box17503_9_gram1004_run : box17503_9_gram1003_left.bind (run row17503Orientation.signs 48 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250a31050a891a440a1a081708187318031) = box17503_9_gram1004_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250a31050a891a440a1a081708187318031 box17503_9_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250 box17503_9_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a285 box17503_9_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a981978193819081 box17503_9_gram1004_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076 box17503_9_gram1004_run32_eq (box17503_9_gram1004_run40_eq)))))

def box17503_9_gram1004 : Tree 11 := .close 48 0x219891a4829492a3a9439381a341843184a042a021a03240a920431042989076a28570a4918492a3a9819781938190818431403184a082a042a032a04310a2859184605243814081904184a082a0a250a31050a891a440a1a081708187318031
private theorem box17503_9_gram1004_checked : box17503_9_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1003_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1004_run (by decide +kernel)

private def box17503_9_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1003_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a4a08140818031))).map Grid.toRows)
private def box17503_9_gram1005_run0 : Option (Grid 11) := box17503_9_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1005_run0_eq : (box17503_9_gram1003_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a4a08140818031)) = box17503_9_gram1005_run0 := by decide +kernel

private theorem box17503_9_gram1005_run : box17503_9_gram1003_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a4a08140818031) = box17503_9_gram1005_run0 :=
  box17503_9_gram1005_run0_eq

private def box17503_9_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1005_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1005_left : Option (Grid 11) := box17503_9_gram1005_leftRows.map Grid.ofRows
private theorem box17503_9_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1005_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1005_left := by decide +kernel

private def box17503_9_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1005_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1005_right : Option (Grid 11) := box17503_9_gram1005_rightRows.map Grid.ofRows
private theorem box17503_9_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1005_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1005_right := by decide +kernel

private def box17503_9_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1005_left.bind (run row17503Orientation.signs 8 0x906292a121a0a9809580a285908182a0a28591846052904184a082a0a25050a891a440a1a081))).map Grid.toRows)
private def box17503_9_gram1006_run0 : Option (Grid 11) := box17503_9_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1006_run0_eq : (box17503_9_gram1005_left.bind (run row17503Orientation.signs 8 0x906292a121a0a9809580a285908182a0a28591846052904184a082a0a25050a891a440a1a081)) = box17503_9_gram1006_run0 := by decide +kernel

private def box17503_9_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1006_run0.bind (run row17503Orientation.signs 8 0x906292a121a0a9809580a285908182a0a28591846052))).map Grid.toRows)
private def box17503_9_gram1006_run8 : Option (Grid 11) := box17503_9_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1006_run8_eq : (box17503_9_gram1006_run0.bind (run row17503Orientation.signs 8 0x906292a121a0a9809580a285908182a0a28591846052)) = box17503_9_gram1006_run8 := by decide +kernel

private def box17503_9_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1006_run8.bind (run row17503Orientation.signs 3 0x906292a121a0))).map Grid.toRows)
private def box17503_9_gram1006_run16 : Option (Grid 11) := box17503_9_gram1006_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1006_run16_eq : (box17503_9_gram1006_run8.bind (run row17503Orientation.signs 3 0x906292a121a0)) = box17503_9_gram1006_run16 := by decide +kernel

private theorem box17503_9_gram1006_run : box17503_9_gram1005_left.bind (run row17503Orientation.signs 19 0x906292a121a0a9809580a285908182a0a28591846052904184a082a0a25050a891a440a1a081) = box17503_9_gram1006_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x906292a121a0a9809580a285908182a0a28591846052904184a082a0a25050a891a440a1a081 box17503_9_gram1006_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x906292a121a0a9809580a285908182a0a28591846052 box17503_9_gram1006_run8_eq (box17503_9_gram1006_run16_eq))

private def box17503_9_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1006_run16 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1006_left : Option (Grid 11) := box17503_9_gram1006_leftRows.map Grid.ofRows
private theorem box17503_9_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1006_run16 0 0 8 10 (-85348871611687) false = box17503_9_gram1006_left := by decide +kernel

private def box17503_9_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1006_run16 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1006_right : Option (Grid 11) := box17503_9_gram1006_rightRows.map Grid.ofRows
private theorem box17503_9_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1006_run16 0 0 8 10 (-85348871611687) true = box17503_9_gram1006_right := by decide +kernel

private def box17503_9_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1006_left.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a1408121a0a920a2859184906292a184a0a980))).map Grid.toRows)
private def box17503_9_gram1007_run0 : Option (Grid 11) := box17503_9_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1007_run0_eq : (box17503_9_gram1006_left.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a1408121a0a920a2859184906292a184a0a980)) = box17503_9_gram1007_run0 := by decide +kernel

private def box17503_9_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1007_run0.bind (run row17503Orientation.signs 7 0xa9219180a94091a4905292a14081))).map Grid.toRows)
private def box17503_9_gram1007_run8 : Option (Grid 11) := box17503_9_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1007_run8_eq : (box17503_9_gram1007_run0.bind (run row17503Orientation.signs 7 0xa9219180a94091a4905292a14081)) = box17503_9_gram1007_run8 := by decide +kernel

private theorem box17503_9_gram1007_run : box17503_9_gram1006_left.bind (run row17503Orientation.signs 15 0xa9219180a94091a4905292a1408121a0a920a2859184906292a184a0a980) = box17503_9_gram1007_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa9219180a94091a4905292a1408121a0a920a2859184906292a184a0a980 box17503_9_gram1007_run0_eq (box17503_9_gram1007_run8_eq)

def box17503_9_gram1007 : Tree 11 := .close 15 0xa9219180a94091a4905292a1408121a0a920a2859184906292a184a0a980
private theorem box17503_9_gram1007_checked : box17503_9_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1006_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1007_run (by decide +kernel)

private def box17503_9_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1006_right.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a3104310a2859285918440a1a08184a082a0))).map Grid.toRows)
private def box17503_9_gram1008_run0 : Option (Grid 11) := box17503_9_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1008_run0_eq : (box17503_9_gram1006_right.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a3104310a2859285918440a1a08184a082a0)) = box17503_9_gram1008_run0 := by decide +kernel

private def box17503_9_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1008_run0.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a310))).map Grid.toRows)
private def box17503_9_gram1008_run8 : Option (Grid 11) := box17503_9_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1008_run8_eq : (box17503_9_gram1008_run0.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a310)) = box17503_9_gram1008_run8 := by decide +kernel

private def box17503_9_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1008_run8.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a193814381))).map Grid.toRows)
private def box17503_9_gram1008_run16 : Option (Grid 11) := box17503_9_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1008_run16_eq : (box17503_9_gram1008_run8.bind (run row17503Orientation.signs 8 0xa920a21021a9a28591a490a4a943905292a193814381)) = box17503_9_gram1008_run16 := by decide +kernel

private def box17503_9_gram1008_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1008_run16.bind (run row17503Orientation.signs 3 0xa920a21021a9))).map Grid.toRows)
private def box17503_9_gram1008_run24 : Option (Grid 11) := box17503_9_gram1008_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1008_run24_eq : (box17503_9_gram1008_run16.bind (run row17503Orientation.signs 3 0xa920a21021a9)) = box17503_9_gram1008_run24 := by decide +kernel

private theorem box17503_9_gram1008_run : box17503_9_gram1006_right.bind (run row17503Orientation.signs 27 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a3104310a2859285918440a1a08184a082a0) = box17503_9_gram1008_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a3104310a2859285918440a1a08184a082a0 box17503_9_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a310 box17503_9_gram1008_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa920a21021a9a28591a490a4a943905292a193814381 box17503_9_gram1008_run16_eq (box17503_9_gram1008_run24_eq)))

def box17503_9_gram1008 : Tree 11 := .close 27 0xa920a21021a9a28591a490a4a943905292a1938143814081a32184a082a032a021a0a920a3104310a2859285918440a1a08184a082a0
private theorem box17503_9_gram1008_checked : box17503_9_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1006_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1008_run (by decide +kernel)

def box17503_9_gram1006 : Tree 11 := .split 19 0x906292a121a0a9809580a285908182a0a28591846052904184a082a0a25050a891a440a1a081 8 10 (-85348871611687) box17503_9_gram1007 box17503_9_gram1008
private theorem box17503_9_gram1006_checked : box17503_9_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1006_run box17503_9_gram1006_left_eq box17503_9_gram1006_right_eq box17503_9_gram1007_checked box17503_9_gram1008_checked

private def box17503_9_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1005_right.bind (run row17503Orientation.signs 8 0x9081321091a4a981904182a021a0a28591a46052a98182a0a250a31050a891a440a1a981a041))).map Grid.toRows)
private def box17503_9_gram1009_run0 : Option (Grid 11) := box17503_9_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1009_run0_eq : (box17503_9_gram1005_right.bind (run row17503Orientation.signs 8 0x9081321091a4a981904182a021a0a28591a46052a98182a0a250a31050a891a440a1a981a041)) = box17503_9_gram1009_run0 := by decide +kernel

private def box17503_9_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1009_run0.bind (run row17503Orientation.signs 8 0x9081321091a4a981904182a021a0a28591a46052a981))).map Grid.toRows)
private def box17503_9_gram1009_run8 : Option (Grid 11) := box17503_9_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1009_run8_eq : (box17503_9_gram1009_run0.bind (run row17503Orientation.signs 8 0x9081321091a4a981904182a021a0a28591a46052a981)) = box17503_9_gram1009_run8 := by decide +kernel

private def box17503_9_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1009_run8.bind (run row17503Orientation.signs 3 0x9081321091a4))).map Grid.toRows)
private def box17503_9_gram1009_run16 : Option (Grid 11) := box17503_9_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1009_run16_eq : (box17503_9_gram1009_run8.bind (run row17503Orientation.signs 3 0x9081321091a4)) = box17503_9_gram1009_run16 := by decide +kernel

private theorem box17503_9_gram1009_run : box17503_9_gram1005_right.bind (run row17503Orientation.signs 19 0x9081321091a4a981904182a021a0a28591a46052a98182a0a250a31050a891a440a1a981a041) = box17503_9_gram1009_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9081321091a4a981904182a021a0a28591a46052a98182a0a250a31050a891a440a1a981a041 box17503_9_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9081321091a4a981904182a021a0a28591a46052a981 box17503_9_gram1009_run8_eq (box17503_9_gram1009_run16_eq))

private def box17503_9_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1009_run16 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1009_left : Option (Grid 11) := box17503_9_gram1009_leftRows.map Grid.ofRows
private theorem box17503_9_gram1009_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1009_run16 0 0 8 10 (-85348871611687) false = box17503_9_gram1009_left := by decide +kernel

private def box17503_9_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1009_run16 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1009_right : Option (Grid 11) := box17503_9_gram1009_rightRows.map Grid.ofRows
private theorem box17503_9_gram1009_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1009_run16 0 0 8 10 (-85348871611687) true = box17503_9_gram1009_right := by decide +kernel

private def box17503_9_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1009_left.bind (run row17503Orientation.signs 8 0xa042429692a39381408142a0648086a7a28591a487a184a1a980))).map Grid.toRows)
private def box17503_9_gram1010_run0 : Option (Grid 11) := box17503_9_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1010_run0_eq : (box17503_9_gram1009_left.bind (run row17503Orientation.signs 8 0xa042429692a39381408142a0648086a7a28591a487a184a1a980)) = box17503_9_gram1010_run0 := by decide +kernel

private def box17503_9_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1010_run0.bind (run row17503Orientation.signs 5 0xa042429692a393814081))).map Grid.toRows)
private def box17503_9_gram1010_run8 : Option (Grid 11) := box17503_9_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1010_run8_eq : (box17503_9_gram1010_run0.bind (run row17503Orientation.signs 5 0xa042429692a393814081)) = box17503_9_gram1010_run8 := by decide +kernel

private theorem box17503_9_gram1010_run : box17503_9_gram1009_left.bind (run row17503Orientation.signs 13 0xa042429692a39381408142a0648086a7a28591a487a184a1a980) = box17503_9_gram1010_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa042429692a39381408142a0648086a7a28591a487a184a1a980 box17503_9_gram1010_run0_eq (box17503_9_gram1010_run8_eq)

def box17503_9_gram1010 : Tree 11 := .close 13 0xa042429692a39381408142a0648086a7a28591a487a184a1a980
private theorem box17503_9_gram1010_checked : box17503_9_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1009_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1010_run (by decide +kernel)

private def box17503_9_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1009_right.bind (run row17503Orientation.signs 8 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0a3104310a28591a440a1a08182a0a980))).map Grid.toRows)
private def box17503_9_gram1011_run0 : Option (Grid 11) := box17503_9_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1011_run0_eq : (box17503_9_gram1009_right.bind (run row17503Orientation.signs 8 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0a3104310a28591a440a1a08182a0a980)) = box17503_9_gram1011_run0 := by decide +kernel

private def box17503_9_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1011_run0.bind (run row17503Orientation.signs 8 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0))).map Grid.toRows)
private def box17503_9_gram1011_run8 : Option (Grid 11) := box17503_9_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1011_run8_eq : (box17503_9_gram1011_run0.bind (run row17503Orientation.signs 8 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0)) = box17503_9_gram1011_run8 := by decide +kernel

private def box17503_9_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1011_run8.bind (run row17503Orientation.signs 6 0xa240429692a36480642086a7))).map Grid.toRows)
private def box17503_9_gram1011_run16 : Option (Grid 11) := box17503_9_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1011_run16_eq : (box17503_9_gram1011_run8.bind (run row17503Orientation.signs 6 0xa240429692a36480642086a7)) = box17503_9_gram1011_run16 := by decide +kernel

private theorem box17503_9_gram1011_run : box17503_9_gram1009_right.bind (run row17503Orientation.signs 22 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0a3104310a28591a440a1a08182a0a980) = box17503_9_gram1011_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0a3104310a28591a440a1a08182a0a980 box17503_9_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0 box17503_9_gram1011_run8_eq (box17503_9_gram1011_run16_eq))

def box17503_9_gram1011 : Tree 11 := .close 22 0xa240429692a36480642086a7a28587a3a9439381438184a082a042a0a3104310a28591a440a1a08182a0a980
private theorem box17503_9_gram1011_checked : box17503_9_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1009_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1011_run (by decide +kernel)

def box17503_9_gram1009 : Tree 11 := .split 19 0x9081321091a4a981904182a021a0a28591a46052a98182a0a250a31050a891a440a1a981a041 8 10 (-85348871611687) box17503_9_gram1010 box17503_9_gram1011
private theorem box17503_9_gram1009_checked : box17503_9_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1005_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1009_run box17503_9_gram1009_left_eq box17503_9_gram1009_right_eq box17503_9_gram1010_checked box17503_9_gram1011_checked

def box17503_9_gram1005 : Tree 11 := .split 7 0x91a4a980904191a4a08140818031 1 10 (185942216481569) box17503_9_gram1006 box17503_9_gram1009
private theorem box17503_9_gram1005_checked : box17503_9_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1003_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1005_run box17503_9_gram1005_left_eq box17503_9_gram1005_right_eq box17503_9_gram1006_checked box17503_9_gram1009_checked

def box17503_9_gram1003 : Tree 11 := .split 0 0x0 1 8 (76568496231627) box17503_9_gram1004 box17503_9_gram1005
private theorem box17503_9_gram1003_checked : box17503_9_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1003_run box17503_9_gram1003_left_eq box17503_9_gram1003_right_eq box17503_9_gram1004_checked box17503_9_gram1005_checked

private def box17503_9_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1002_right.bind (run row17503Orientation.signs 8 0x9184a285403184a082a04310a285403182a0a285438184a082a0431040a1a081))).map Grid.toRows)
private def box17503_9_gram1012_run0 : Option (Grid 11) := box17503_9_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1012_run0_eq : (box17503_9_gram1002_right.bind (run row17503Orientation.signs 8 0x9184a285403184a082a04310a285403182a0a285438184a082a0431040a1a081)) = box17503_9_gram1012_run0 := by decide +kernel

private def box17503_9_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1012_run0.bind (run row17503Orientation.signs 8 0x9184a285403184a082a04310a2854031))).map Grid.toRows)
private def box17503_9_gram1012_run8 : Option (Grid 11) := box17503_9_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1012_run8_eq : (box17503_9_gram1012_run0.bind (run row17503Orientation.signs 8 0x9184a285403184a082a04310a2854031)) = box17503_9_gram1012_run8 := by decide +kernel

private theorem box17503_9_gram1012_run : box17503_9_gram1002_right.bind (run row17503Orientation.signs 16 0x9184a285403184a082a04310a285403182a0a285438184a082a0431040a1a081) = box17503_9_gram1012_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9184a285403184a082a04310a285403182a0a285438184a082a0431040a1a081 box17503_9_gram1012_run0_eq (box17503_9_gram1012_run8_eq)

private def box17503_9_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1012_run8 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram1012_left : Option (Grid 11) := box17503_9_gram1012_leftRows.map Grid.ofRows
private theorem box17503_9_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1012_run8 0 0 1 8 (76568496231627) false = box17503_9_gram1012_left := by decide +kernel

private def box17503_9_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1012_run8 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram1012_right : Option (Grid 11) := box17503_9_gram1012_rightRows.map Grid.ofRows
private theorem box17503_9_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1012_run8 0 0 1 8 (76568496231627) true = box17503_9_gram1012_right := by decide +kernel

private def box17503_9_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1012_left.bind (run row17503Orientation.signs 8 0x9084906260526032804184319231403184a032a021a0a140a310431050a8938491844381a08140819041843180314310))).map Grid.toRows)
private def box17503_9_gram1013_run0 : Option (Grid 11) := box17503_9_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1013_run0_eq : (box17503_9_gram1012_left.bind (run row17503Orientation.signs 8 0x9084906260526032804184319231403184a032a021a0a140a310431050a8938491844381a08140819041843180314310)) = box17503_9_gram1013_run0 := by decide +kernel

private def box17503_9_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1013_run0.bind (run row17503Orientation.signs 8 0x9084906260526032804184319231403184a032a021a0a140a310431050a89384))).map Grid.toRows)
private def box17503_9_gram1013_run8 : Option (Grid 11) := box17503_9_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1013_run8_eq : (box17503_9_gram1013_run0.bind (run row17503Orientation.signs 8 0x9084906260526032804184319231403184a032a021a0a140a310431050a89384)) = box17503_9_gram1013_run8 := by decide +kernel

private def box17503_9_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1013_run8.bind (run row17503Orientation.signs 8 0x90849062605260328041843192314031))).map Grid.toRows)
private def box17503_9_gram1013_run16 : Option (Grid 11) := box17503_9_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1013_run16_eq : (box17503_9_gram1013_run8.bind (run row17503Orientation.signs 8 0x90849062605260328041843192314031)) = box17503_9_gram1013_run16 := by decide +kernel

private theorem box17503_9_gram1013_run : box17503_9_gram1012_left.bind (run row17503Orientation.signs 24 0x9084906260526032804184319231403184a032a021a0a140a310431050a8938491844381a08140819041843180314310) = box17503_9_gram1013_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9084906260526032804184319231403184a032a021a0a140a310431050a8938491844381a08140819041843180314310 box17503_9_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9084906260526032804184319231403184a032a021a0a140a310431050a89384 box17503_9_gram1013_run8_eq (box17503_9_gram1013_run16_eq))

def box17503_9_gram1013 : Tree 11 := .close 24 0x9084906260526032804184319231403184a032a021a0a140a310431050a8938491844381a08140819041843180314310
private theorem box17503_9_gram1013_checked : box17503_9_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1013_run (by decide +kernel)

private def box17503_9_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1012_right.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a28591844381403184a082a0431050a84381a08190418031))).map Grid.toRows)
private def box17503_9_gram1014_run0 : Option (Grid 11) := box17503_9_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run0_eq : (box17503_9_gram1012_right.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a28591844381403184a082a0431050a84381a08190418031)) = box17503_9_gram1014_run0 := by decide +kernel

private def box17503_9_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run0.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a285918443814031))).map Grid.toRows)
private def box17503_9_gram1014_run8 : Option (Grid 11) := box17503_9_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run8_eq : (box17503_9_gram1014_run0.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a285918443814031)) = box17503_9_gram1014_run8 := by decide +kernel

private def box17503_9_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run8.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081))).map Grid.toRows)
private def box17503_9_gram1014_run16 : Option (Grid 11) := box17503_9_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run16_eq : (box17503_9_gram1014_run8.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081)) = box17503_9_gram1014_run16 := by decide +kernel

private def box17503_9_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run16.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285))).map Grid.toRows)
private def box17503_9_gram1014_run24 : Option (Grid 11) := box17503_9_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run24_eq : (box17503_9_gram1014_run16.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285)) = box17503_9_gram1014_run24 := by decide +kernel

private def box17503_9_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run24.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052))).map Grid.toRows)
private def box17503_9_gram1014_run32 : Option (Grid 11) := box17503_9_gram1014_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run32_eq : (box17503_9_gram1014_run24.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052)) = box17503_9_gram1014_run32 := by decide +kernel

private def box17503_9_gram1014_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run32.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381))).map Grid.toRows)
private def box17503_9_gram1014_run40 : Option (Grid 11) := box17503_9_gram1014_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run40_eq : (box17503_9_gram1014_run32.bind (run row17503Orientation.signs 8 0xa0949052a9329381908192313210219891a492a3a9439381)) = box17503_9_gram1014_run40 := by decide +kernel

private def box17503_9_gram1014_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1014_run40.bind (run row17503Orientation.signs 4 0xa0949052a9329381))).map Grid.toRows)
private def box17503_9_gram1014_run48 : Option (Grid 11) := box17503_9_gram1014_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1014_run48_eq : (box17503_9_gram1014_run40.bind (run row17503Orientation.signs 4 0xa0949052a9329381)) = box17503_9_gram1014_run48 := by decide +kernel

private theorem box17503_9_gram1014_run : box17503_9_gram1012_right.bind (run row17503Orientation.signs 52 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a28591844381403184a082a0431050a84381a08190418031) = box17503_9_gram1014_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a28591844381403184a082a0431050a84381a08190418031 box17503_9_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a285918443814031 box17503_9_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081 box17503_9_gram1014_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285 box17503_9_gram1014_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052 box17503_9_gram1014_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa0949052a9329381908192313210219891a492a3a9439381 box17503_9_gram1014_run40_eq (box17503_9_gram1014_run48_eq))))))

def box17503_9_gram1014 : Tree 11 := .close 52 0xa0949052a9329381908192313210219891a492a3a9439381a341a9803240a9204310429891849052438190818431403184a042a043109285918443818431403184a0958043109081403121a032804310a28591844381403184a082a0431050a84381a08190418031
private theorem box17503_9_gram1014_checked : box17503_9_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1014_run (by decide +kernel)

def box17503_9_gram1012 : Tree 11 := .split 16 0x9184a285403184a082a04310a285403182a0a285438184a082a0431040a1a081 1 8 (76568496231627) box17503_9_gram1013 box17503_9_gram1014
private theorem box17503_9_gram1012_checked : box17503_9_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1012_run box17503_9_gram1012_left_eq box17503_9_gram1012_right_eq box17503_9_gram1013_checked box17503_9_gram1014_checked

def box17503_9_gram1002 : Tree 11 := .split 2 0xa041a031 8 10 (-72774703502951) box17503_9_gram1003 box17503_9_gram1012
private theorem box17503_9_gram1002_checked : box17503_9_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram990_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1002_run box17503_9_gram1002_left_eq box17503_9_gram1002_right_eq box17503_9_gram1003_checked box17503_9_gram1012_checked

def box17503_9_gram990 : Tree 11 := .split 1 0x8031 1 10 (173368048372834) box17503_9_gram991 box17503_9_gram1002
private theorem box17503_9_gram990_checked : box17503_9_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram986_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram990_run box17503_9_gram990_left_eq box17503_9_gram990_right_eq box17503_9_gram991_checked box17503_9_gram1002_checked

def box17503_9_gram986 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram987 box17503_9_gram990
private theorem box17503_9_gram986_checked : box17503_9_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram985_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram986_run box17503_9_gram986_left_eq box17503_9_gram986_right_eq box17503_9_gram987_checked box17503_9_gram990_checked

private theorem box17503_9_gram1015_run : box17503_9_gram985_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram985_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram985_right

private def box17503_9_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_right 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram1015_left : Option (Grid 11) := box17503_9_gram1015_leftRows.map Grid.ofRows
private theorem box17503_9_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_9_gram985_right 0 0 1 8 (52178918559892) false = box17503_9_gram1015_left := by decide +kernel

private def box17503_9_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram985_right 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram1015_right : Option (Grid 11) := box17503_9_gram1015_rightRows.map Grid.ofRows
private theorem box17503_9_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_9_gram985_right 0 0 1 8 (52178918559892) true = box17503_9_gram1015_right := by decide +kernel

private def box17503_9_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1015_left.bind (run row17503Orientation.signs 6 0xa180a14080a340a1a381a081))).map Grid.toRows)
private def box17503_9_gram1016_run0 : Option (Grid 11) := box17503_9_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1016_run0_eq : (box17503_9_gram1015_left.bind (run row17503Orientation.signs 6 0xa180a14080a340a1a381a081)) = box17503_9_gram1016_run0 := by decide +kernel

private theorem box17503_9_gram1016_run : box17503_9_gram1015_left.bind (run row17503Orientation.signs 6 0xa180a14080a340a1a381a081) = box17503_9_gram1016_run0 :=
  box17503_9_gram1016_run0_eq

def box17503_9_gram1016 : Tree 11 := .close 6 0xa180a14080a340a1a381a081
private theorem box17503_9_gram1016_checked : box17503_9_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1015_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1016_run (by decide +kernel)

private def box17503_9_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1015_right.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_9_gram1017_run0 : Option (Grid 11) := box17503_9_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run0_eq : (box17503_9_gram1015_right.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a043104381408184a040a1a081a0838031)) = box17503_9_gram1017_run0 := by decide +kernel

private def box17503_9_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run0.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a0))).map Grid.toRows)
private def box17503_9_gram1017_run8 : Option (Grid 11) := box17503_9_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run8_eq : (box17503_9_gram1017_run0.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a0)) = box17503_9_gram1017_run8 := by decide +kernel

private def box17503_9_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run8.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a04310))).map Grid.toRows)
private def box17503_9_gram1017_run16 : Option (Grid 11) := box17503_9_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run16_eq : (box17503_9_gram1017_run8.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a04310)) = box17503_9_gram1017_run16 := by decide +kernel

private def box17503_9_gram1017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run16.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041))).map Grid.toRows)
private def box17503_9_gram1017_run24 : Option (Grid 11) := box17503_9_gram1017_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run24_eq : (box17503_9_gram1017_run16.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041)) = box17503_9_gram1017_run24 := by decide +kernel

private def box17503_9_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run24.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310))).map Grid.toRows)
private def box17503_9_gram1017_run32 : Option (Grid 11) := box17503_9_gram1017_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run32_eq : (box17503_9_gram1017_run24.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310)) = box17503_9_gram1017_run32 := by decide +kernel

private def box17503_9_gram1017_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run32.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a04310))).map Grid.toRows)
private def box17503_9_gram1017_run40 : Option (Grid 11) := box17503_9_gram1017_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run40_eq : (box17503_9_gram1017_run32.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a04310)) = box17503_9_gram1017_run40 := by decide +kernel

private def box17503_9_gram1017_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run40.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840))).map Grid.toRows)
private def box17503_9_gram1017_run48 : Option (Grid 11) := box17503_9_gram1017_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run48_eq : (box17503_9_gram1017_run40.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840)) = box17503_9_gram1017_run48 := by decide +kernel

private def box17503_9_gram1017_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run48.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a0431093849184))).map Grid.toRows)
private def box17503_9_gram1017_run56 : Option (Grid 11) := box17503_9_gram1017_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run56_eq : (box17503_9_gram1017_run48.bind (run row17503Orientation.signs 8 0x53a84381a081a34180418431403184a0431093849184)) = box17503_9_gram1017_run56 := by decide +kernel

private def box17503_9_gram1017_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_run56.bind (run row17503Orientation.signs 3 0x53a84381a081))).map Grid.toRows)
private def box17503_9_gram1017_run64 : Option (Grid 11) := box17503_9_gram1017_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1017_run64_eq : (box17503_9_gram1017_run56.bind (run row17503Orientation.signs 3 0x53a84381a081)) = box17503_9_gram1017_run64 := by decide +kernel

private theorem box17503_9_gram1017_run : box17503_9_gram1015_right.bind (run row17503Orientation.signs 67 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a043104381408184a040a1a081a0838031) = box17503_9_gram1017_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a043104381408184a040a1a081a0838031 box17503_9_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a0 box17503_9_gram1017_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a04310 box17503_9_gram1017_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041 box17503_9_gram1017_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310 box17503_9_gram1017_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a04310 box17503_9_gram1017_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840 box17503_9_gram1017_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x53a84381a081a34180418431403184a0431093849184 box17503_9_gram1017_run56_eq (box17503_9_gram1017_run64_eq))))))))

private def box17503_9_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1017_run64 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram1017_left : Option (Grid 11) := box17503_9_gram1017_leftRows.map Grid.ofRows
private theorem box17503_9_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1017_run64 0 0 1 10 (173368048372834) false = box17503_9_gram1017_left := by decide +kernel

private def box17503_9_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1017_run64 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram1017_right : Option (Grid 11) := box17503_9_gram1017_rightRows.map Grid.ofRows
private theorem box17503_9_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1017_run64 0 0 1 10 (173368048372834) true = box17503_9_gram1017_right := by decide +kernel

private def box17503_9_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_left.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381a081a34180418431403184a0a8404310))).map Grid.toRows)
private def box17503_9_gram1018_run0 : Option (Grid 11) := box17503_9_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1018_run0_eq : (box17503_9_gram1017_left.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381a081a34180418431403184a0a8404310)) = box17503_9_gram1018_run0 := by decide +kernel

private def box17503_9_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1018_run0.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381))).map Grid.toRows)
private def box17503_9_gram1018_run8 : Option (Grid 11) := box17503_9_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1018_run8_eq : (box17503_9_gram1018_run0.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381)) = box17503_9_gram1018_run8 := by decide +kernel

private def box17503_9_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1018_run8.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a140))).map Grid.toRows)
private def box17503_9_gram1018_run16 : Option (Grid 11) := box17503_9_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1018_run16_eq : (box17503_9_gram1018_run8.bind (run row17503Orientation.signs 8 0x905290818041923184a032a081a09580a250a140)) = box17503_9_gram1018_run16 := by decide +kernel

private def box17503_9_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1018_run16.bind (run row17503Orientation.signs 2 0x90529081))).map Grid.toRows)
private def box17503_9_gram1018_run24 : Option (Grid 11) := box17503_9_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1018_run24_eq : (box17503_9_gram1018_run16.bind (run row17503Orientation.signs 2 0x90529081)) = box17503_9_gram1018_run24 := by decide +kernel

private theorem box17503_9_gram1018_run : box17503_9_gram1017_left.bind (run row17503Orientation.signs 26 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381a081a34180418431403184a0a8404310) = box17503_9_gram1018_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381a081a34180418431403184a0a8404310 box17503_9_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381 box17503_9_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905290818041923184a032a081a09580a250a140 box17503_9_gram1018_run16_eq (box17503_9_gram1018_run24_eq)))

def box17503_9_gram1018 : Tree 11 := .close 26 0x905290818041923184a032a081a09580a250a14095a893a850a891a49084a943a9814381a081a34180418431403184a0a8404310
private theorem box17503_9_gram1018_checked : box17503_9_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1017_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1018_run (by decide +kernel)

private def box17503_9_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1017_right.bind (run row17503Orientation.signs 8 0x90529231903132a0a25093a850a895a3a943a341a041))).map Grid.toRows)
private def box17503_9_gram1019_run0 : Option (Grid 11) := box17503_9_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1019_run0_eq : (box17503_9_gram1017_right.bind (run row17503Orientation.signs 8 0x90529231903132a0a25093a850a895a3a943a341a041)) = box17503_9_gram1019_run0 := by decide +kernel

private def box17503_9_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1019_run0.bind (run row17503Orientation.signs 3 0x905292319031))).map Grid.toRows)
private def box17503_9_gram1019_run8 : Option (Grid 11) := box17503_9_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1019_run8_eq : (box17503_9_gram1019_run0.bind (run row17503Orientation.signs 3 0x905292319031)) = box17503_9_gram1019_run8 := by decide +kernel

private theorem box17503_9_gram1019_run : box17503_9_gram1017_right.bind (run row17503Orientation.signs 11 0x90529231903132a0a25093a850a895a3a943a341a041) = box17503_9_gram1019_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90529231903132a0a25093a850a895a3a943a341a041 box17503_9_gram1019_run0_eq (box17503_9_gram1019_run8_eq)

def box17503_9_gram1019 : Tree 11 := .close 11 0x90529231903132a0a25093a850a895a3a943a341a041
private theorem box17503_9_gram1019_checked : box17503_9_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1017_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1019_run (by decide +kernel)

def box17503_9_gram1017 : Tree 11 := .split 67 0x53a84381a081a34180418431403184a043109384918481434381a08180418431403184a0a840431081434381a0818041403184a0431081434381a08180418431403184a04310814343818041403184a0431043818041403184a0431043818041403184a043108041403184a0431043819041403184a043104381408184a040a1a081a0838031 1 10 (173368048372834) box17503_9_gram1018 box17503_9_gram1019
private theorem box17503_9_gram1017_checked : box17503_9_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1015_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1017_run box17503_9_gram1017_left_eq box17503_9_gram1017_right_eq box17503_9_gram1018_checked box17503_9_gram1019_checked

def box17503_9_gram1015 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram1016 box17503_9_gram1017
private theorem box17503_9_gram1015_checked : box17503_9_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1015_run box17503_9_gram1015_left_eq box17503_9_gram1015_right_eq box17503_9_gram1016_checked box17503_9_gram1017_checked

def box17503_9_gram985 : Tree 11 := .split 1 0xa041 8 10 (-47626367285480) box17503_9_gram986 box17503_9_gram1015
theorem box17503_9_gram985_checked : box17503_9_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram985_run box17503_9_gram985_left_eq box17503_9_gram985_right_eq box17503_9_gram986_checked box17503_9_gram1015_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

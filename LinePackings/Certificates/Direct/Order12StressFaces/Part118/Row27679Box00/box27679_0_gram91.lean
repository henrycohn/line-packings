module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_0_gram91_run : box27679_0_gram59_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram59_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram59_right

private def box27679_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram59_right 0 0 1 7 (-79918759240297) false).map Grid.toRows)
private def box27679_0_gram91_left : Option (Grid 12) := box27679_0_gram91_leftRows.map Grid.ofRows
private theorem box27679_0_gram91_left_eq : splitChild? row27679Orientation.signs box27679_0_gram59_right 0 0 1 7 (-79918759240297) false = box27679_0_gram91_left := by decide +kernel

private def box27679_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram59_right 0 0 1 7 (-79918759240297) true).map Grid.toRows)
private def box27679_0_gram91_right : Option (Grid 12) := box27679_0_gram91_rightRows.map Grid.ofRows
private theorem box27679_0_gram91_right_eq : splitChild? row27679Orientation.signs box27679_0_gram59_right 0 0 1 7 (-79918759240297) true = box27679_0_gram91_right := by decide +kernel

private theorem box27679_0_gram92_run : box27679_0_gram91_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram91_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram91_left

private def box27679_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram91_left 0 0 3 4 (183644609522106) false).map Grid.toRows)
private def box27679_0_gram92_left : Option (Grid 12) := box27679_0_gram92_leftRows.map Grid.ofRows
private theorem box27679_0_gram92_left_eq : splitChild? row27679Orientation.signs box27679_0_gram91_left 0 0 3 4 (183644609522106) false = box27679_0_gram92_left := by decide +kernel

private def box27679_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram91_left 0 0 3 4 (183644609522106) true).map Grid.toRows)
private def box27679_0_gram92_right : Option (Grid 12) := box27679_0_gram92_rightRows.map Grid.ofRows
private theorem box27679_0_gram92_right_eq : splitChild? row27679Orientation.signs box27679_0_gram91_left 0 0 3 4 (183644609522106) true = box27679_0_gram92_right := by decide +kernel

private theorem box27679_0_gram93_run : box27679_0_gram92_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram92_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram92_left

private def box27679_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram92_left 0 0 1 7 (-90970239434695) false).map Grid.toRows)
private def box27679_0_gram93_left : Option (Grid 12) := box27679_0_gram93_leftRows.map Grid.ofRows
private theorem box27679_0_gram93_left_eq : splitChild? row27679Orientation.signs box27679_0_gram92_left 0 0 1 7 (-90970239434695) false = box27679_0_gram93_left := by decide +kernel

private def box27679_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram92_left 0 0 1 7 (-90970239434695) true).map Grid.toRows)
private def box27679_0_gram93_right : Option (Grid 12) := box27679_0_gram93_rightRows.map Grid.ofRows
private theorem box27679_0_gram93_right_eq : splitChild? row27679Orientation.signs box27679_0_gram92_left 0 0 1 7 (-90970239434695) true = box27679_0_gram93_right := by decide +kernel

private theorem box27679_0_gram94_run : box27679_0_gram93_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram93_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram93_left

private def box27679_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram93_left 0 0 3 4 (173477015361618) false).map Grid.toRows)
private def box27679_0_gram94_left : Option (Grid 12) := box27679_0_gram94_leftRows.map Grid.ofRows
private theorem box27679_0_gram94_left_eq : splitChild? row27679Orientation.signs box27679_0_gram93_left 0 0 3 4 (173477015361618) false = box27679_0_gram94_left := by decide +kernel

private def box27679_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram93_left 0 0 3 4 (173477015361618) true).map Grid.toRows)
private def box27679_0_gram94_right : Option (Grid 12) := box27679_0_gram94_rightRows.map Grid.ofRows
private theorem box27679_0_gram94_right_eq : splitChild? row27679Orientation.signs box27679_0_gram93_left 0 0 3 4 (173477015361618) true = box27679_0_gram94_right := by decide +kernel

private def box27679_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram94_left.bind (run row27679Orientation.signs 26 0x716575a3a352a321a397a387a132a971a821a165a673a39761972173756352637632974132709740a38791439043734170414031))).map Grid.toRows)
private def box27679_0_gram95_run0 : Option (Grid 12) := box27679_0_gram95_run0Rows.map Grid.ofRows
private theorem box27679_0_gram95_run0_eq : (box27679_0_gram94_left.bind (run row27679Orientation.signs 26 0x716575a3a352a321a397a387a132a971a821a165a673a39761972173756352637632974132709740a38791439043734170414031)) = box27679_0_gram95_run0 := by decide +kernel

private theorem box27679_0_gram95_run : box27679_0_gram94_left.bind (run row27679Orientation.signs 26 0x716575a3a352a321a397a387a132a971a821a165a673a39761972173756352637632974132709740a38791439043734170414031) = box27679_0_gram95_run0 :=
  box27679_0_gram95_run0_eq

def box27679_0_gram95 : Tree 12 := .close 26 0x716575a3a352a321a397a387a132a971a821a165a673a39761972173756352637632974132709740a38791439043734170414031
private theorem box27679_0_gram95_checked : box27679_0_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram95_run (by decide +kernel)

private def box27679_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram94_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7a165a6737632a132b781b1903270a897a3976197b08421737632974198317031b49032709140a387b184b084b193819384739843914390438043734170414031))).map Grid.toRows)
private def box27679_0_gram96_run0 : Option (Grid 12) := box27679_0_gram96_run0Rows.map Grid.ofRows
private theorem box27679_0_gram96_run0_eq : (box27679_0_gram94_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7a165a6737632a132b781b1903270a897a3976197b08421737632974198317031b49032709140a387b184b084b193819384739843914390438043734170414031)) = box27679_0_gram96_run0 := by decide +kernel

private def box27679_0_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram96_run0.bind (run row27679Orientation.signs 3 0x71baa1b8b1a7))).map Grid.toRows)
private def box27679_0_gram96_run32 : Option (Grid 12) := box27679_0_gram96_run32Rows.map Grid.ofRows
private theorem box27679_0_gram96_run32_eq : (box27679_0_gram96_run0.bind (run row27679Orientation.signs 3 0x71baa1b8b1a7)) = box27679_0_gram96_run32 := by decide +kernel

private theorem box27679_0_gram96_run : box27679_0_gram94_right.bind (run row27679Orientation.signs 35 0x71baa1b8b1a7a165a6737632a132b781b1903270a897a3976197b08421737632974198317031b49032709140a387b184b084b193819384739843914390438043734170414031) = box27679_0_gram96_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x71baa1b8b1a7a165a6737632a132b781b1903270a897a3976197b08421737632974198317031b49032709140a387b184b084b193819384739843914390438043734170414031 box27679_0_gram96_run0_eq (box27679_0_gram96_run32_eq)

def box27679_0_gram96 : Tree 12 := .close 35 0x71baa1b8b1a7a165a6737632a132b781b1903270a897a3976197b08421737632974198317031b49032709140a387b184b084b193819384739843914390438043734170414031
private theorem box27679_0_gram96_checked : box27679_0_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram96_run (by decide +kernel)

def box27679_0_gram94 : Tree 12 := .split 0 0x0 3 4 (173477015361618) box27679_0_gram95 box27679_0_gram96
private theorem box27679_0_gram94_checked : box27679_0_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram94_run box27679_0_gram94_left_eq box27679_0_gram94_right_eq box27679_0_gram95_checked box27679_0_gram96_checked

private theorem box27679_0_gram97_run : box27679_0_gram93_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram93_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram93_right

private def box27679_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram93_right 0 0 3 4 (173477015361618) false).map Grid.toRows)
private def box27679_0_gram97_left : Option (Grid 12) := box27679_0_gram97_leftRows.map Grid.ofRows
private theorem box27679_0_gram97_left_eq : splitChild? row27679Orientation.signs box27679_0_gram93_right 0 0 3 4 (173477015361618) false = box27679_0_gram97_left := by decide +kernel

private def box27679_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram93_right 0 0 3 4 (173477015361618) true).map Grid.toRows)
private def box27679_0_gram97_right : Option (Grid 12) := box27679_0_gram97_rightRows.map Grid.ofRows
private theorem box27679_0_gram97_right_eq : splitChild? row27679Orientation.signs box27679_0_gram93_right 0 0 3 4 (173477015361618) true = box27679_0_gram97_right := by decide +kernel

private def box27679_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram97_left.bind (run row27679Orientation.signs 28 0x716575a3a3525341a321a387a165a673a1325471a821a3976197a17582732173756352637632974132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_0_gram98_run0 : Option (Grid 12) := box27679_0_gram98_run0Rows.map Grid.ofRows
private theorem box27679_0_gram98_run0_eq : (box27679_0_gram97_left.bind (run row27679Orientation.signs 28 0x716575a3a3525341a321a387a165a673a1325471a821a3976197a17582732173756352637632974132709140a38791439043734170414031)) = box27679_0_gram98_run0 := by decide +kernel

private theorem box27679_0_gram98_run : box27679_0_gram97_left.bind (run row27679Orientation.signs 28 0x716575a3a3525341a321a387a165a673a1325471a821a3976197a17582732173756352637632974132709140a38791439043734170414031) = box27679_0_gram98_run0 :=
  box27679_0_gram98_run0_eq

def box27679_0_gram98 : Tree 12 := .close 28 0x716575a3a3525341a321a387a165a673a1325471a821a3976197a17582732173756352637632974132709140a38791439043734170414031
private theorem box27679_0_gram98_checked : box27679_0_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram97_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram98_run (by decide +kernel)

private def box27679_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram97_right.bind (run row27679Orientation.signs 29 0x71baa1b8b1a7a165a67361737632b781b1903270a897a397b184b084974198317031b4908430a387b084b1938193984391439043804373414031))).map Grid.toRows)
private def box27679_0_gram99_run0 : Option (Grid 12) := box27679_0_gram99_run0Rows.map Grid.ofRows
private theorem box27679_0_gram99_run0_eq : (box27679_0_gram97_right.bind (run row27679Orientation.signs 29 0x71baa1b8b1a7a165a67361737632b781b1903270a897a397b184b084974198317031b4908430a387b084b1938193984391439043804373414031)) = box27679_0_gram99_run0 := by decide +kernel

private theorem box27679_0_gram99_run : box27679_0_gram97_right.bind (run row27679Orientation.signs 29 0x71baa1b8b1a7a165a67361737632b781b1903270a897a397b184b084974198317031b4908430a387b084b1938193984391439043804373414031) = box27679_0_gram99_run0 :=
  box27679_0_gram99_run0_eq

def box27679_0_gram99 : Tree 12 := .close 29 0x71baa1b8b1a7a165a67361737632b781b1903270a897a397b184b084974198317031b4908430a387b084b1938193984391439043804373414031
private theorem box27679_0_gram99_checked : box27679_0_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram97_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram99_run (by decide +kernel)

def box27679_0_gram97 : Tree 12 := .split 0 0x0 3 4 (173477015361618) box27679_0_gram98 box27679_0_gram99
private theorem box27679_0_gram97_checked : box27679_0_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram93_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram97_run box27679_0_gram97_left_eq box27679_0_gram97_right_eq box27679_0_gram98_checked box27679_0_gram99_checked

def box27679_0_gram93 : Tree 12 := .split 0 0x0 1 7 (-90970239434695) box27679_0_gram94 box27679_0_gram97
private theorem box27679_0_gram93_checked : box27679_0_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram92_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram93_run box27679_0_gram93_left_eq box27679_0_gram93_right_eq box27679_0_gram94_checked box27679_0_gram97_checked

private def box27679_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram92_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_0_gram100_run0 : Option (Grid 12) := box27679_0_gram100_run0Rows.map Grid.ofRows
private theorem box27679_0_gram100_run0_eq : (box27679_0_gram92_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_0_gram100_run0 := by decide +kernel

private theorem box27679_0_gram100_run : box27679_0_gram92_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_0_gram100_run0 :=
  box27679_0_gram100_run0_eq

def box27679_0_gram100 : Tree 12 := .close 1 0x4183
private theorem box27679_0_gram100_checked : box27679_0_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram92_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram100_run (by decide +kernel)

def box27679_0_gram92 : Tree 12 := .split 0 0x0 3 4 (183644609522106) box27679_0_gram93 box27679_0_gram100
private theorem box27679_0_gram92_checked : box27679_0_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram91_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram92_run box27679_0_gram92_left_eq box27679_0_gram92_right_eq box27679_0_gram93_checked box27679_0_gram100_checked

private def box27679_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram91_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_0_gram101_run0 : Option (Grid 12) := box27679_0_gram101_run0Rows.map Grid.ofRows
private theorem box27679_0_gram101_run0_eq : (box27679_0_gram91_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_0_gram101_run0 := by decide +kernel

private theorem box27679_0_gram101_run : box27679_0_gram91_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_0_gram101_run0 :=
  box27679_0_gram101_run0_eq

private def box27679_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram101_run0 0 0 3 4 (182848950092139) false).map Grid.toRows)
private def box27679_0_gram101_left : Option (Grid 12) := box27679_0_gram101_leftRows.map Grid.ofRows
private theorem box27679_0_gram101_left_eq : splitChild? row27679Orientation.signs box27679_0_gram101_run0 0 0 3 4 (182848950092139) false = box27679_0_gram101_left := by decide +kernel

private def box27679_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram101_run0 0 0 3 4 (182848950092139) true).map Grid.toRows)
private def box27679_0_gram101_right : Option (Grid 12) := box27679_0_gram101_rightRows.map Grid.ofRows
private theorem box27679_0_gram101_right_eq : splitChild? row27679Orientation.signs box27679_0_gram101_run0 0 0 3 4 (182848950092139) true = box27679_0_gram101_right := by decide +kernel

private def box27679_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram101_left.bind (run row27679Orientation.signs 5 0x21303270914091434031))).map Grid.toRows)
private def box27679_0_gram102_run0 : Option (Grid 12) := box27679_0_gram102_run0Rows.map Grid.ofRows
private theorem box27679_0_gram102_run0_eq : (box27679_0_gram101_left.bind (run row27679Orientation.signs 5 0x21303270914091434031)) = box27679_0_gram102_run0 := by decide +kernel

private theorem box27679_0_gram102_run : box27679_0_gram101_left.bind (run row27679Orientation.signs 5 0x21303270914091434031) = box27679_0_gram102_run0 :=
  box27679_0_gram102_run0_eq

private def box27679_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram102_run0 0 0 1 7 (-68867279045899) false).map Grid.toRows)
private def box27679_0_gram102_left : Option (Grid 12) := box27679_0_gram102_leftRows.map Grid.ofRows
private theorem box27679_0_gram102_left_eq : splitChild? row27679Orientation.signs box27679_0_gram102_run0 0 0 1 7 (-68867279045899) false = box27679_0_gram102_left := by decide +kernel

private def box27679_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram102_run0 0 0 1 7 (-68867279045899) true).map Grid.toRows)
private def box27679_0_gram102_right : Option (Grid 12) := box27679_0_gram102_rightRows.map Grid.ofRows
private theorem box27679_0_gram102_right_eq : splitChild? row27679Orientation.signs box27679_0_gram102_run0 0 0 1 7 (-68867279045899) true = box27679_0_gram102_right := by decide +kernel

private def box27679_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram102_left.bind (run row27679Orientation.signs 11 0x5471756376323270213070313270a397974173417041))).map Grid.toRows)
private def box27679_0_gram103_run0 : Option (Grid 12) := box27679_0_gram103_run0Rows.map Grid.ofRows
private theorem box27679_0_gram103_run0_eq : (box27679_0_gram102_left.bind (run row27679Orientation.signs 11 0x5471756376323270213070313270a397974173417041)) = box27679_0_gram103_run0 := by decide +kernel

private theorem box27679_0_gram103_run : box27679_0_gram102_left.bind (run row27679Orientation.signs 11 0x5471756376323270213070313270a397974173417041) = box27679_0_gram103_run0 :=
  box27679_0_gram103_run0_eq

private def box27679_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram103_run0 0 0 3 4 (173079185646634) false).map Grid.toRows)
private def box27679_0_gram103_left : Option (Grid 12) := box27679_0_gram103_leftRows.map Grid.ofRows
private theorem box27679_0_gram103_left_eq : splitChild? row27679Orientation.signs box27679_0_gram103_run0 0 0 3 4 (173079185646634) false = box27679_0_gram103_left := by decide +kernel

private def box27679_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram103_run0 0 0 3 4 (173079185646634) true).map Grid.toRows)
private def box27679_0_gram103_right : Option (Grid 12) := box27679_0_gram103_rightRows.map Grid.ofRows
private theorem box27679_0_gram103_right_eq : splitChild? row27679Orientation.signs box27679_0_gram103_run0 0 0 3 4 (173079185646634) true = box27679_0_gram103_right := by decide +kernel

private def box27679_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram103_left.bind (run row27679Orientation.signs 32 0xa781a87181a7a187a165a673a132a8212130a397a387a17582736173756376329741a821827032709140a1752173756391439043804376327341534170414031))).map Grid.toRows)
private def box27679_0_gram104_run0 : Option (Grid 12) := box27679_0_gram104_run0Rows.map Grid.ofRows
private theorem box27679_0_gram104_run0_eq : (box27679_0_gram103_left.bind (run row27679Orientation.signs 32 0xa781a87181a7a187a165a673a132a8212130a397a387a17582736173756376329741a821827032709140a1752173756391439043804376327341534170414031)) = box27679_0_gram104_run0 := by decide +kernel

private theorem box27679_0_gram104_run : box27679_0_gram103_left.bind (run row27679Orientation.signs 32 0xa781a87181a7a187a165a673a132a8212130a397a387a17582736173756376329741a821827032709140a1752173756391439043804376327341534170414031) = box27679_0_gram104_run0 :=
  box27679_0_gram104_run0_eq

def box27679_0_gram104 : Tree 12 := .close 32 0xa781a87181a7a187a165a673a132a8212130a397a387a17582736173756376329741a821827032709140a1752173756391439043804376327341534170414031
private theorem box27679_0_gram104_checked : box27679_0_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram104_run (by decide +kernel)

private def box27679_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram103_right.bind (run row27679Orientation.signs 29 0xa165a673a1736173a653a3527632a321327021303210a397a165a6736173217352637632a13297417031327091402130a3879043734170414031))).map Grid.toRows)
private def box27679_0_gram105_run0 : Option (Grid 12) := box27679_0_gram105_run0Rows.map Grid.ofRows
private theorem box27679_0_gram105_run0_eq : (box27679_0_gram103_right.bind (run row27679Orientation.signs 29 0xa165a673a1736173a653a3527632a321327021303210a397a165a6736173217352637632a13297417031327091402130a3879043734170414031)) = box27679_0_gram105_run0 := by decide +kernel

private theorem box27679_0_gram105_run : box27679_0_gram103_right.bind (run row27679Orientation.signs 29 0xa165a673a1736173a653a3527632a321327021303210a397a165a6736173217352637632a13297417031327091402130a3879043734170414031) = box27679_0_gram105_run0 :=
  box27679_0_gram105_run0_eq

def box27679_0_gram105 : Tree 12 := .close 29 0xa165a673a1736173a653a3527632a321327021303210a397a165a6736173217352637632a13297417031327091402130a3879043734170414031
private theorem box27679_0_gram105_checked : box27679_0_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram105_run (by decide +kernel)

def box27679_0_gram103 : Tree 12 := .split 11 0x5471756376323270213070313270a397974173417041 3 4 (173079185646634) box27679_0_gram104 box27679_0_gram105
private theorem box27679_0_gram103_checked : box27679_0_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram103_run box27679_0_gram103_left_eq box27679_0_gram103_right_eq box27679_0_gram104_checked box27679_0_gram105_checked

private def box27679_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram102_right.bind (run row27679Orientation.signs 25 0x75a1a187a165a673617375637632a8213210a165a673617321737632827121303210217321303210a397a387217397417341))).map Grid.toRows)
private def box27679_0_gram106_run0 : Option (Grid 12) := box27679_0_gram106_run0Rows.map Grid.ofRows
private theorem box27679_0_gram106_run0_eq : (box27679_0_gram102_right.bind (run row27679Orientation.signs 25 0x75a1a187a165a673617375637632a8213210a165a673617321737632827121303210217321303210a397a387217397417341)) = box27679_0_gram106_run0 := by decide +kernel

private theorem box27679_0_gram106_run : box27679_0_gram102_right.bind (run row27679Orientation.signs 25 0x75a1a187a165a673617375637632a8213210a165a673617321737632827121303210217321303210a397a387217397417341) = box27679_0_gram106_run0 :=
  box27679_0_gram106_run0_eq

def box27679_0_gram106 : Tree 12 := .close 25 0x75a1a187a165a673617375637632a8213210a165a673617321737632827121303210217321303210a397a387217397417341
private theorem box27679_0_gram106_checked : box27679_0_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram102_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram106_run (by decide +kernel)

def box27679_0_gram102 : Tree 12 := .split 5 0x21303270914091434031 1 7 (-68867279045899) box27679_0_gram103 box27679_0_gram106
private theorem box27679_0_gram102_checked : box27679_0_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram102_run box27679_0_gram102_left_eq box27679_0_gram102_right_eq box27679_0_gram103_checked box27679_0_gram106_checked

private def box27679_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram101_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_0_gram107_run0 : Option (Grid 12) := box27679_0_gram107_run0Rows.map Grid.ofRows
private theorem box27679_0_gram107_run0_eq : (box27679_0_gram101_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_0_gram107_run0 := by decide +kernel

private theorem box27679_0_gram107_run : box27679_0_gram101_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_0_gram107_run0 :=
  box27679_0_gram107_run0_eq

def box27679_0_gram107 : Tree 12 := .close 1 0x4183
private theorem box27679_0_gram107_checked : box27679_0_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram101_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram107_run (by decide +kernel)

def box27679_0_gram101 : Tree 12 := .split 2 0x70317341 3 4 (182848950092139) box27679_0_gram102 box27679_0_gram107
private theorem box27679_0_gram101_checked : box27679_0_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram91_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram101_run box27679_0_gram101_left_eq box27679_0_gram101_right_eq box27679_0_gram102_checked box27679_0_gram107_checked

def box27679_0_gram91 : Tree 12 := .split 0 0x0 1 7 (-79918759240297) box27679_0_gram92 box27679_0_gram101
theorem box27679_0_gram91_checked : box27679_0_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram91_run box27679_0_gram91_left_eq box27679_0_gram91_right_eq box27679_0_gram92_checked box27679_0_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

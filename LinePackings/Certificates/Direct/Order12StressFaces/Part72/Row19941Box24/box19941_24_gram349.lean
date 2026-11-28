module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram349_run : box19941_24_gram221_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram221_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram221_right

private def box19941_24_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_right 0 0 3 11 (-72042579107137) false).map Grid.toRows)
private def box19941_24_gram349_left : Option (Grid 12) := box19941_24_gram349_leftRows.map Grid.ofRows
private theorem box19941_24_gram349_left_eq : splitChild? row19941Orientation.signs box19941_24_gram221_right 0 0 3 11 (-72042579107137) false = box19941_24_gram349_left := by decide +kernel

private def box19941_24_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_right 0 0 3 11 (-72042579107137) true).map Grid.toRows)
private def box19941_24_gram349_right : Option (Grid 12) := box19941_24_gram349_rightRows.map Grid.ofRows
private theorem box19941_24_gram349_right_eq : splitChild? row19941Orientation.signs box19941_24_gram221_right 0 0 3 11 (-72042579107137) true = box19941_24_gram349_right := by decide +kernel

private theorem box19941_24_gram350_run : box19941_24_gram349_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram349_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram349_left

private def box19941_24_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram349_left 0 0 4 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram350_left : Option (Grid 12) := box19941_24_gram350_leftRows.map Grid.ofRows
private theorem box19941_24_gram350_left_eq : splitChild? row19941Orientation.signs box19941_24_gram349_left 0 0 4 11 (162951414352494) false = box19941_24_gram350_left := by decide +kernel

private def box19941_24_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram349_left 0 0 4 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram350_right : Option (Grid 12) := box19941_24_gram350_rightRows.map Grid.ofRows
private theorem box19941_24_gram350_right_eq : splitChild? row19941Orientation.signs box19941_24_gram349_left 0 0 4 11 (162951414352494) true = box19941_24_gram350_right := by decide +kernel

private theorem box19941_24_gram351_run : box19941_24_gram350_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram350_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram350_left

private def box19941_24_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram350_left 0 0 1 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram351_left : Option (Grid 12) := box19941_24_gram351_leftRows.map Grid.ofRows
private theorem box19941_24_gram351_left_eq : splitChild? row19941Orientation.signs box19941_24_gram350_left 0 0 1 11 (72042579107136) false = box19941_24_gram351_left := by decide +kernel

private def box19941_24_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram350_left 0 0 1 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram351_right : Option (Grid 12) := box19941_24_gram351_rightRows.map Grid.ofRows
private theorem box19941_24_gram351_right_eq : splitChild? row19941Orientation.signs box19941_24_gram350_left 0 0 1 11 (72042579107136) true = box19941_24_gram351_right := by decide +kernel

private theorem box19941_24_gram352_run : box19941_24_gram351_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram351_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram351_left

private def box19941_24_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram351_left 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram352_left : Option (Grid 12) := box19941_24_gram352_leftRows.map Grid.ofRows
private theorem box19941_24_gram352_left_eq : splitChild? row19941Orientation.signs box19941_24_gram351_left 0 0 3 11 (-94769787918477) false = box19941_24_gram352_left := by decide +kernel

private def box19941_24_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram351_left 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram352_right : Option (Grid 12) := box19941_24_gram352_rightRows.map Grid.ofRows
private theorem box19941_24_gram352_right_eq : splitChild? row19941Orientation.signs box19941_24_gram351_left 0 0 3 11 (-94769787918477) true = box19941_24_gram352_right := by decide +kernel

private theorem box19941_24_gram353_run : box19941_24_gram352_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram352_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram352_left

private def box19941_24_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram352_left 0 0 4 11 (140224205541154) false).map Grid.toRows)
private def box19941_24_gram353_left : Option (Grid 12) := box19941_24_gram353_leftRows.map Grid.ofRows
private theorem box19941_24_gram353_left_eq : splitChild? row19941Orientation.signs box19941_24_gram352_left 0 0 4 11 (140224205541154) false = box19941_24_gram353_left := by decide +kernel

private def box19941_24_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram352_left 0 0 4 11 (140224205541154) true).map Grid.toRows)
private def box19941_24_gram353_right : Option (Grid 12) := box19941_24_gram353_rightRows.map Grid.ofRows
private theorem box19941_24_gram353_right_eq : splitChild? row19941Orientation.signs box19941_24_gram352_left 0 0 4 11 (140224205541154) true = box19941_24_gram353_right := by decide +kernel

private def box19941_24_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram353_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram354_run0 : Option (Grid 12) := box19941_24_gram354_run0Rows.map Grid.ofRows
private theorem box19941_24_gram354_run0_eq : (box19941_24_gram353_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram354_run0 := by decide +kernel

private theorem box19941_24_gram354_run : box19941_24_gram353_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram354_run0 :=
  box19941_24_gram354_run0_eq

private def box19941_24_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram354_run0 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram354_left : Option (Grid 12) := box19941_24_gram354_leftRows.map Grid.ofRows
private theorem box19941_24_gram354_left_eq : splitChild? row19941Orientation.signs box19941_24_gram354_run0 0 0 1 11 (49315370295797) false = box19941_24_gram354_left := by decide +kernel

private def box19941_24_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram354_run0 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram354_right : Option (Grid 12) := box19941_24_gram354_rightRows.map Grid.ofRows
private theorem box19941_24_gram354_right_eq : splitChild? row19941Orientation.signs box19941_24_gram354_run0 0 0 1 11 (49315370295797) true = box19941_24_gram354_right := by decide +kernel

private def box19941_24_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram354_left.bind (run row19941Orientation.signs 4 0x43b7a1b474b1b7a1))).map Grid.toRows)
private def box19941_24_gram355_run0 : Option (Grid 12) := box19941_24_gram355_run0Rows.map Grid.ofRows
private theorem box19941_24_gram355_run0_eq : (box19941_24_gram354_left.bind (run row19941Orientation.signs 4 0x43b7a1b474b1b7a1)) = box19941_24_gram355_run0 := by decide +kernel

private theorem box19941_24_gram355_run : box19941_24_gram354_left.bind (run row19941Orientation.signs 4 0x43b7a1b474b1b7a1) = box19941_24_gram355_run0 :=
  box19941_24_gram355_run0_eq

private def box19941_24_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram355_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram355_left : Option (Grid 12) := box19941_24_gram355_leftRows.map Grid.ofRows
private theorem box19941_24_gram355_left_eq : splitChild? row19941Orientation.signs box19941_24_gram355_run0 0 0 1 11 (37951765890127) false = box19941_24_gram355_left := by decide +kernel

private def box19941_24_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram355_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram355_right : Option (Grid 12) := box19941_24_gram355_rightRows.map Grid.ofRows
private theorem box19941_24_gram355_right_eq : splitChild? row19941Orientation.signs box19941_24_gram355_run0 0 0 1 11 (37951765890127) true = box19941_24_gram355_right := by decide +kernel

private def box19941_24_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram355_left.bind (run row19941Orientation.signs 9 0xb453536265325341324043b5425354b143b1))).map Grid.toRows)
private def box19941_24_gram356_run0 : Option (Grid 12) := box19941_24_gram356_run0Rows.map Grid.ofRows
private theorem box19941_24_gram356_run0_eq : (box19941_24_gram355_left.bind (run row19941Orientation.signs 9 0xb453536265325341324043b5425354b143b1)) = box19941_24_gram356_run0 := by decide +kernel

private theorem box19941_24_gram356_run : box19941_24_gram355_left.bind (run row19941Orientation.signs 9 0xb453536265325341324043b5425354b143b1) = box19941_24_gram356_run0 :=
  box19941_24_gram356_run0_eq

def box19941_24_gram356 : Tree 12 := .close 9 0xb453536265325341324043b5425354b143b1
private theorem box19941_24_gram356_checked : box19941_24_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram355_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram356_run (by decide +kernel)

private def box19941_24_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram355_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031))).map Grid.toRows)
private def box19941_24_gram357_run0 : Option (Grid 12) := box19941_24_gram357_run0Rows.map Grid.ofRows
private theorem box19941_24_gram357_run0_eq : (box19941_24_gram355_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031)) = box19941_24_gram357_run0 := by decide +kernel

private theorem box19941_24_gram357_run : box19941_24_gram355_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031) = box19941_24_gram357_run0 :=
  box19941_24_gram357_run0_eq

def box19941_24_gram357 : Tree 12 := .close 6 0xb730b31070b1b7a1b051b031
private theorem box19941_24_gram357_checked : box19941_24_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram355_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram357_run (by decide +kernel)

def box19941_24_gram355 : Tree 12 := .split 4 0x43b7a1b474b1b7a1 1 11 (37951765890127) box19941_24_gram356 box19941_24_gram357
private theorem box19941_24_gram355_checked : box19941_24_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram355_run box19941_24_gram355_left_eq box19941_24_gram355_right_eq box19941_24_gram356_checked box19941_24_gram357_checked

private def box19941_24_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram354_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_24_gram358_run0 : Option (Grid 12) := box19941_24_gram358_run0Rows.map Grid.ofRows
private theorem box19941_24_gram358_run0_eq : (box19941_24_gram354_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_24_gram358_run0 := by decide +kernel

private theorem box19941_24_gram358_run : box19941_24_gram354_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_24_gram358_run0 :=
  box19941_24_gram358_run0_eq

private def box19941_24_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram358_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram358_left : Option (Grid 12) := box19941_24_gram358_leftRows.map Grid.ofRows
private theorem box19941_24_gram358_left_eq : splitChild? row19941Orientation.signs box19941_24_gram358_run0 0 0 1 11 (60678974701466) false = box19941_24_gram358_left := by decide +kernel

private def box19941_24_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram358_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram358_right : Option (Grid 12) := box19941_24_gram358_rightRows.map Grid.ofRows
private theorem box19941_24_gram358_right_eq : splitChild? row19941Orientation.signs box19941_24_gram358_run0 0 0 1 11 (60678974701466) true = box19941_24_gram358_right := by decide +kernel

private def box19941_24_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram358_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051))).map Grid.toRows)
private def box19941_24_gram359_run0 : Option (Grid 12) := box19941_24_gram359_run0Rows.map Grid.ofRows
private theorem box19941_24_gram359_run0_eq : (box19941_24_gram358_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051)) = box19941_24_gram359_run0 := by decide +kernel

private theorem box19941_24_gram359_run : box19941_24_gram358_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051) = box19941_24_gram359_run0 :=
  box19941_24_gram359_run0_eq

def box19941_24_gram359 : Tree 12 := .close 5 0x10b3b07370b1b7a1b051
private theorem box19941_24_gram359_checked : box19941_24_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram358_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram359_run (by decide +kernel)

private def box19941_24_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731))).map Grid.toRows)
private def box19941_24_gram360_run0 : Option (Grid 12) := box19941_24_gram360_run0Rows.map Grid.ofRows
private theorem box19941_24_gram360_run0_eq : (box19941_24_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731)) = box19941_24_gram360_run0 := by decide +kernel

private theorem box19941_24_gram360_run : box19941_24_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731) = box19941_24_gram360_run0 :=
  box19941_24_gram360_run0_eq

def box19941_24_gram360 : Tree 12 := .close 6 0xb7a1b74174bab7a474b1b731
private theorem box19941_24_gram360_checked : box19941_24_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram360_run (by decide +kernel)

def box19941_24_gram358 : Tree 12 := .split 3 0x74baa1b4b731 1 11 (60678974701466) box19941_24_gram359 box19941_24_gram360
private theorem box19941_24_gram358_checked : box19941_24_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram354_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram358_run box19941_24_gram358_left_eq box19941_24_gram358_right_eq box19941_24_gram359_checked box19941_24_gram360_checked

def box19941_24_gram354 : Tree 12 := .split 1 0xa1b4 1 11 (49315370295797) box19941_24_gram355 box19941_24_gram358
private theorem box19941_24_gram354_checked : box19941_24_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram353_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram354_run box19941_24_gram354_left_eq box19941_24_gram354_right_eq box19941_24_gram355_checked box19941_24_gram358_checked

private def box19941_24_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram353_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram361_run0 : Option (Grid 12) := box19941_24_gram361_run0Rows.map Grid.ofRows
private theorem box19941_24_gram361_run0_eq : (box19941_24_gram353_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram361_run0 := by decide +kernel

private theorem box19941_24_gram361_run : box19941_24_gram353_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram361_run0 :=
  box19941_24_gram361_run0_eq

private def box19941_24_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram361_run0 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram361_left : Option (Grid 12) := box19941_24_gram361_leftRows.map Grid.ofRows
private theorem box19941_24_gram361_left_eq : splitChild? row19941Orientation.signs box19941_24_gram361_run0 0 0 1 11 (49315370295797) false = box19941_24_gram361_left := by decide +kernel

private def box19941_24_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram361_run0 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram361_right : Option (Grid 12) := box19941_24_gram361_rightRows.map Grid.ofRows
private theorem box19941_24_gram361_right_eq : splitChild? row19941Orientation.signs box19941_24_gram361_run0 0 0 1 11 (49315370295797) true = box19941_24_gram361_right := by decide +kernel

private def box19941_24_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram361_left.bind (run row19941Orientation.signs 17 0x52b3b25353626532324065204310b21043b742b550b454b140b1b7a1b251b041b031))).map Grid.toRows)
private def box19941_24_gram362_run0 : Option (Grid 12) := box19941_24_gram362_run0Rows.map Grid.ofRows
private theorem box19941_24_gram362_run0_eq : (box19941_24_gram361_left.bind (run row19941Orientation.signs 17 0x52b3b25353626532324065204310b21043b742b550b454b140b1b7a1b251b041b031)) = box19941_24_gram362_run0 := by decide +kernel

private theorem box19941_24_gram362_run : box19941_24_gram361_left.bind (run row19941Orientation.signs 17 0x52b3b25353626532324065204310b21043b742b550b454b140b1b7a1b251b041b031) = box19941_24_gram362_run0 :=
  box19941_24_gram362_run0_eq

def box19941_24_gram362 : Tree 12 := .close 17 0x52b3b25353626532324065204310b21043b742b550b454b140b1b7a1b251b041b031
private theorem box19941_24_gram362_checked : box19941_24_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram361_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram362_run (by decide +kernel)

private def box19941_24_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram361_right.bind (run row19941Orientation.signs 10 0xb47575b475a474b1b7a174baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_24_gram363_run0 : Option (Grid 12) := box19941_24_gram363_run0Rows.map Grid.ofRows
private theorem box19941_24_gram363_run0_eq : (box19941_24_gram361_right.bind (run row19941Orientation.signs 10 0xb47575b475a474b1b7a174baa1b4a5b154b1b731)) = box19941_24_gram363_run0 := by decide +kernel

private theorem box19941_24_gram363_run : box19941_24_gram361_right.bind (run row19941Orientation.signs 10 0xb47575b475a474b1b7a174baa1b4a5b154b1b731) = box19941_24_gram363_run0 :=
  box19941_24_gram363_run0_eq

def box19941_24_gram363 : Tree 12 := .close 10 0xb47575b475a474b1b7a174baa1b4a5b154b1b731
private theorem box19941_24_gram363_checked : box19941_24_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram361_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram363_run (by decide +kernel)

def box19941_24_gram361 : Tree 12 := .split 1 0xa1b4 1 11 (49315370295797) box19941_24_gram362 box19941_24_gram363
private theorem box19941_24_gram361_checked : box19941_24_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram353_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram361_run box19941_24_gram361_left_eq box19941_24_gram361_right_eq box19941_24_gram362_checked box19941_24_gram363_checked

def box19941_24_gram353 : Tree 12 := .split 0 0x0 4 11 (140224205541154) box19941_24_gram354 box19941_24_gram361
private theorem box19941_24_gram353_checked : box19941_24_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram352_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram353_run box19941_24_gram353_left_eq box19941_24_gram353_right_eq box19941_24_gram354_checked box19941_24_gram361_checked

private def box19941_24_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram352_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231))).map Grid.toRows)
private def box19941_24_gram364_run0 : Option (Grid 12) := box19941_24_gram364_run0Rows.map Grid.ofRows
private theorem box19941_24_gram364_run0_eq : (box19941_24_gram352_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231)) = box19941_24_gram364_run0 := by decide +kernel

private theorem box19941_24_gram364_run : box19941_24_gram352_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231) = box19941_24_gram364_run0 :=
  box19941_24_gram364_run0_eq

def box19941_24_gram364 : Tree 12 := .close 7 0x312032b5b210b031b083b052b231
private theorem box19941_24_gram364_checked : box19941_24_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram352_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram364_run (by decide +kernel)

def box19941_24_gram352 : Tree 12 := .split 0 0x0 3 11 (-94769787918477) box19941_24_gram353 box19941_24_gram364
private theorem box19941_24_gram352_checked : box19941_24_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram351_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram352_run box19941_24_gram352_left_eq box19941_24_gram352_right_eq box19941_24_gram353_checked box19941_24_gram364_checked

private theorem box19941_24_gram365_run : box19941_24_gram351_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram351_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram351_right

private def box19941_24_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram351_right 0 0 1 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram365_left : Option (Grid 12) := box19941_24_gram365_leftRows.map Grid.ofRows
private theorem box19941_24_gram365_left_eq : splitChild? row19941Orientation.signs box19941_24_gram351_right 0 0 1 11 (94769787918475) false = box19941_24_gram365_left := by decide +kernel

private def box19941_24_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram351_right 0 0 1 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram365_right : Option (Grid 12) := box19941_24_gram365_rightRows.map Grid.ofRows
private theorem box19941_24_gram365_right_eq : splitChild? row19941Orientation.signs box19941_24_gram351_right 0 0 1 11 (94769787918475) true = box19941_24_gram365_right := by decide +kernel

private def box19941_24_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram365_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_24_gram366_run0 : Option (Grid 12) := box19941_24_gram366_run0Rows.map Grid.ofRows
private theorem box19941_24_gram366_run0_eq : (box19941_24_gram365_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_24_gram366_run0 := by decide +kernel

private theorem box19941_24_gram366_run : box19941_24_gram365_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_24_gram366_run0 :=
  box19941_24_gram366_run0_eq

private def box19941_24_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram366_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram366_left : Option (Grid 12) := box19941_24_gram366_leftRows.map Grid.ofRows
private theorem box19941_24_gram366_left_eq : splitChild? row19941Orientation.signs box19941_24_gram366_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram366_left := by decide +kernel

private def box19941_24_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram366_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram366_right : Option (Grid 12) := box19941_24_gram366_rightRows.map Grid.ofRows
private theorem box19941_24_gram366_right_eq : splitChild? row19941Orientation.signs box19941_24_gram366_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram366_right := by decide +kernel

private def box19941_24_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram366_left.bind (run row19941Orientation.signs 8 0x71baa1b7b7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_24_gram367_run0 : Option (Grid 12) := box19941_24_gram367_run0Rows.map Grid.ofRows
private theorem box19941_24_gram367_run0_eq : (box19941_24_gram366_left.bind (run row19941Orientation.signs 8 0x71baa1b7b7a474b1b7a1b74174bab731)) = box19941_24_gram367_run0 := by decide +kernel

private theorem box19941_24_gram367_run : box19941_24_gram366_left.bind (run row19941Orientation.signs 8 0x71baa1b7b7a474b1b7a1b74174bab731) = box19941_24_gram367_run0 :=
  box19941_24_gram367_run0_eq

def box19941_24_gram367 : Tree 12 := .close 8 0x71baa1b7b7a474b1b7a1b74174bab731
private theorem box19941_24_gram367_checked : box19941_24_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram366_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram367_run (by decide +kernel)

private def box19941_24_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram366_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1))).map Grid.toRows)
private def box19941_24_gram368_run0 : Option (Grid 12) := box19941_24_gram368_run0Rows.map Grid.ofRows
private theorem box19941_24_gram368_run0_eq : (box19941_24_gram366_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1)) = box19941_24_gram368_run0 := by decide +kernel

private theorem box19941_24_gram368_run : box19941_24_gram366_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1) = box19941_24_gram368_run0 :=
  box19941_24_gram368_run0_eq

def box19941_24_gram368 : Tree 12 := .close 6 0xb2312130321021b5b25353b1
private theorem box19941_24_gram368_checked : box19941_24_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram366_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram368_run (by decide +kernel)

def box19941_24_gram366 : Tree 12 := .split 2 0xa1b4b251 3 11 (-94769787918477) box19941_24_gram367 box19941_24_gram368
private theorem box19941_24_gram366_checked : box19941_24_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram365_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram366_run box19941_24_gram366_left_eq box19941_24_gram366_right_eq box19941_24_gram367_checked box19941_24_gram368_checked

private def box19941_24_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram365_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196a6749174907490626152653264b1b691639192719041973161b993b8b6a76194a6749174725364b964a797b4b974b671b74174bab74174bab74174bab051b731))).map Grid.toRows)
private def box19941_24_gram369_run0 : Option (Grid 12) := box19941_24_gram369_run0Rows.map Grid.ofRows
private theorem box19941_24_gram369_run0_eq : (box19941_24_gram365_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196a6749174907490626152653264b1b691639192719041973161b993b8b6a76194a6749174725364b964a797b4b974b671b74174bab74174bab74174bab051b731)) = box19941_24_gram369_run0 := by decide +kernel

private def box19941_24_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram369_run0.bind (run row19941Orientation.signs 8 0x926121306120321061b960b9b6a72196))).map Grid.toRows)
private def box19941_24_gram369_run32 : Option (Grid 12) := box19941_24_gram369_run32Rows.map Grid.ofRows
private theorem box19941_24_gram369_run32_eq : (box19941_24_gram369_run0.bind (run row19941Orientation.signs 8 0x926121306120321061b960b9b6a72196)) = box19941_24_gram369_run32 := by decide +kernel

private theorem box19941_24_gram369_run : box19941_24_gram365_right.bind (run row19941Orientation.signs 40 0x926121306120321061b960b9b6a72196a6749174907490626152653264b1b691639192719041973161b993b8b6a76194a6749174725364b964a797b4b974b671b74174bab74174bab74174bab051b731) = box19941_24_gram369_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x926121306120321061b960b9b6a72196a6749174907490626152653264b1b691639192719041973161b993b8b6a76194a6749174725364b964a797b4b974b671b74174bab74174bab74174bab051b731 box19941_24_gram369_run0_eq (box19941_24_gram369_run32_eq)

def box19941_24_gram369 : Tree 12 := .close 40 0x926121306120321061b960b9b6a72196a6749174907490626152653264b1b691639192719041973161b993b8b6a76194a6749174725364b964a797b4b974b671b74174bab74174bab74174bab051b731
private theorem box19941_24_gram369_checked : box19941_24_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram365_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram369_run (by decide +kernel)

def box19941_24_gram365 : Tree 12 := .split 0 0x0 1 11 (94769787918475) box19941_24_gram366 box19941_24_gram369
private theorem box19941_24_gram365_checked : box19941_24_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram351_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram365_run box19941_24_gram365_left_eq box19941_24_gram365_right_eq box19941_24_gram366_checked box19941_24_gram369_checked

def box19941_24_gram351 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram352 box19941_24_gram365
private theorem box19941_24_gram351_checked : box19941_24_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram350_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram351_run box19941_24_gram351_left_eq box19941_24_gram351_right_eq box19941_24_gram352_checked box19941_24_gram365_checked

private def box19941_24_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram350_right.bind (run row19941Orientation.signs 2 0x91b4b1a4))).map Grid.toRows)
private def box19941_24_gram370_run0 : Option (Grid 12) := box19941_24_gram370_run0Rows.map Grid.ofRows
private theorem box19941_24_gram370_run0_eq : (box19941_24_gram350_right.bind (run row19941Orientation.signs 2 0x91b4b1a4)) = box19941_24_gram370_run0 := by decide +kernel

private theorem box19941_24_gram370_run : box19941_24_gram350_right.bind (run row19941Orientation.signs 2 0x91b4b1a4) = box19941_24_gram370_run0 :=
  box19941_24_gram370_run0_eq

private def box19941_24_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram370_run0 0 0 1 11 (74899989523705) false).map Grid.toRows)
private def box19941_24_gram370_left : Option (Grid 12) := box19941_24_gram370_leftRows.map Grid.ofRows
private theorem box19941_24_gram370_left_eq : splitChild? row19941Orientation.signs box19941_24_gram370_run0 0 0 1 11 (74899989523705) false = box19941_24_gram370_left := by decide +kernel

private def box19941_24_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram370_run0 0 0 1 11 (74899989523705) true).map Grid.toRows)
private def box19941_24_gram370_right : Option (Grid 12) := box19941_24_gram370_rightRows.map Grid.ofRows
private theorem box19941_24_gram370_right_eq : splitChild? row19941Orientation.signs box19941_24_gram370_run0 0 0 1 11 (74899989523705) true = box19941_24_gram370_right := by decide +kernel

private def box19941_24_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram370_left.bind (run row19941Orientation.signs 3 0x93b854b1b941))).map Grid.toRows)
private def box19941_24_gram371_run0 : Option (Grid 12) := box19941_24_gram371_run0Rows.map Grid.ofRows
private theorem box19941_24_gram371_run0_eq : (box19941_24_gram370_left.bind (run row19941Orientation.signs 3 0x93b854b1b941)) = box19941_24_gram371_run0 := by decide +kernel

private theorem box19941_24_gram371_run : box19941_24_gram370_left.bind (run row19941Orientation.signs 3 0x93b854b1b941) = box19941_24_gram371_run0 :=
  box19941_24_gram371_run0_eq

private def box19941_24_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram371_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram371_left : Option (Grid 12) := box19941_24_gram371_leftRows.map Grid.ofRows
private theorem box19941_24_gram371_left_eq : splitChild? row19941Orientation.signs box19941_24_gram371_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram371_left := by decide +kernel

private def box19941_24_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram371_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram371_right : Option (Grid 12) := box19941_24_gram371_rightRows.map Grid.ofRows
private theorem box19941_24_gram371_right_eq : splitChild? row19941Orientation.signs box19941_24_gram371_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram371_right := by decide +kernel

private theorem box19941_24_gram372_run : box19941_24_gram371_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram371_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram371_left

private def box19941_24_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram371_left 0 0 4 11 (185678623163833) false).map Grid.toRows)
private def box19941_24_gram372_left : Option (Grid 12) := box19941_24_gram372_leftRows.map Grid.ofRows
private theorem box19941_24_gram372_left_eq : splitChild? row19941Orientation.signs box19941_24_gram371_left 0 0 4 11 (185678623163833) false = box19941_24_gram372_left := by decide +kernel

private def box19941_24_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram371_left 0 0 4 11 (185678623163833) true).map Grid.toRows)
private def box19941_24_gram372_right : Option (Grid 12) := box19941_24_gram372_rightRows.map Grid.ofRows
private theorem box19941_24_gram372_right_eq : splitChild? row19941Orientation.signs box19941_24_gram371_left 0 0 4 11 (185678623163833) true = box19941_24_gram372_right := by decide +kernel

private def box19941_24_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram372_left.bind (run row19941Orientation.signs 4 0x4391a5b4a1b491b4))).map Grid.toRows)
private def box19941_24_gram373_run0 : Option (Grid 12) := box19941_24_gram373_run0Rows.map Grid.ofRows
private theorem box19941_24_gram373_run0_eq : (box19941_24_gram372_left.bind (run row19941Orientation.signs 4 0x4391a5b4a1b491b4)) = box19941_24_gram373_run0 := by decide +kernel

private theorem box19941_24_gram373_run : box19941_24_gram372_left.bind (run row19941Orientation.signs 4 0x4391a5b4a1b491b4) = box19941_24_gram373_run0 :=
  box19941_24_gram373_run0_eq

private def box19941_24_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram373_run0 0 0 1 11 (53601485920650) false).map Grid.toRows)
private def box19941_24_gram373_left : Option (Grid 12) := box19941_24_gram373_leftRows.map Grid.ofRows
private theorem box19941_24_gram373_left_eq : splitChild? row19941Orientation.signs box19941_24_gram373_run0 0 0 1 11 (53601485920650) false = box19941_24_gram373_left := by decide +kernel

private def box19941_24_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram373_run0 0 0 1 11 (53601485920650) true).map Grid.toRows)
private def box19941_24_gram373_right : Option (Grid 12) := box19941_24_gram373_rightRows.map Grid.ofRows
private theorem box19941_24_gram373_right_eq : splitChild? row19941Orientation.signs box19941_24_gram373_run0 0 0 1 11 (53601485920650) true = box19941_24_gram373_right := by decide +kernel

private def box19941_24_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram373_left.bind (run row19941Orientation.signs 27 0xa17575b4b7a474b371b3b74343b1b7a1a571b31075ba43b774b5a5b475b4a1b475a474b371b3b073a5b174b154b170b1b7a1b051b041))).map Grid.toRows)
private def box19941_24_gram374_run0 : Option (Grid 12) := box19941_24_gram374_run0Rows.map Grid.ofRows
private theorem box19941_24_gram374_run0_eq : (box19941_24_gram373_left.bind (run row19941Orientation.signs 27 0xa17575b4b7a474b371b3b74343b1b7a1a571b31075ba43b774b5a5b475b4a1b475a474b371b3b073a5b174b154b170b1b7a1b051b041)) = box19941_24_gram374_run0 := by decide +kernel

private theorem box19941_24_gram374_run : box19941_24_gram373_left.bind (run row19941Orientation.signs 27 0xa17575b4b7a474b371b3b74343b1b7a1a571b31075ba43b774b5a5b475b4a1b475a474b371b3b073a5b174b154b170b1b7a1b051b041) = box19941_24_gram374_run0 :=
  box19941_24_gram374_run0_eq

def box19941_24_gram374 : Tree 12 := .close 27 0xa17575b4b7a474b371b3b74343b1b7a1a571b31075ba43b774b5a5b475b4a1b475a474b371b3b073a5b174b154b170b1b7a1b051b041
private theorem box19941_24_gram374_checked : box19941_24_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram373_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram374_run (by decide +kernel)

private def box19941_24_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram373_right.bind (run row19941Orientation.signs 11 0x807487b370b3b07370b1b7a174ba84b9a1b4b051b941))).map Grid.toRows)
private def box19941_24_gram375_run0 : Option (Grid 12) := box19941_24_gram375_run0Rows.map Grid.ofRows
private theorem box19941_24_gram375_run0_eq : (box19941_24_gram373_right.bind (run row19941Orientation.signs 11 0x807487b370b3b07370b1b7a174ba84b9a1b4b051b941)) = box19941_24_gram375_run0 := by decide +kernel

private theorem box19941_24_gram375_run : box19941_24_gram373_right.bind (run row19941Orientation.signs 11 0x807487b370b3b07370b1b7a174ba84b9a1b4b051b941) = box19941_24_gram375_run0 :=
  box19941_24_gram375_run0_eq

def box19941_24_gram375 : Tree 12 := .close 11 0x807487b370b3b07370b1b7a174ba84b9a1b4b051b941
private theorem box19941_24_gram375_checked : box19941_24_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram373_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram375_run (by decide +kernel)

def box19941_24_gram373 : Tree 12 := .split 4 0x4391a5b4a1b491b4 1 11 (53601485920650) box19941_24_gram374 box19941_24_gram375
private theorem box19941_24_gram373_checked : box19941_24_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram372_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram373_run box19941_24_gram373_left_eq box19941_24_gram373_right_eq box19941_24_gram374_checked box19941_24_gram375_checked

private def box19941_24_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram372_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_24_gram376_run0 : Option (Grid 12) := box19941_24_gram376_run0Rows.map Grid.ofRows
private theorem box19941_24_gram376_run0_eq : (box19941_24_gram372_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_24_gram376_run0 := by decide +kernel

private theorem box19941_24_gram376_run : box19941_24_gram372_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_24_gram376_run0 :=
  box19941_24_gram376_run0_eq

def box19941_24_gram376 : Tree 12 := .close 1 0xb084
private theorem box19941_24_gram376_checked : box19941_24_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram372_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram376_run (by decide +kernel)

def box19941_24_gram372 : Tree 12 := .split 0 0x0 4 11 (185678623163833) box19941_24_gram373 box19941_24_gram376
private theorem box19941_24_gram372_checked : box19941_24_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram371_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram372_run box19941_24_gram372_left_eq box19941_24_gram372_right_eq box19941_24_gram373_checked box19941_24_gram376_checked

private def box19941_24_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram371_right.bind (run row19941Orientation.signs 9 0x3041403143b040b1b03143b8b083b052b231))).map Grid.toRows)
private def box19941_24_gram377_run0 : Option (Grid 12) := box19941_24_gram377_run0Rows.map Grid.ofRows
private theorem box19941_24_gram377_run0_eq : (box19941_24_gram371_right.bind (run row19941Orientation.signs 9 0x3041403143b040b1b03143b8b083b052b231)) = box19941_24_gram377_run0 := by decide +kernel

private theorem box19941_24_gram377_run : box19941_24_gram371_right.bind (run row19941Orientation.signs 9 0x3041403143b040b1b03143b8b083b052b231) = box19941_24_gram377_run0 :=
  box19941_24_gram377_run0_eq

def box19941_24_gram377 : Tree 12 := .close 9 0x3041403143b040b1b03143b8b083b052b231
private theorem box19941_24_gram377_checked : box19941_24_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram371_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram377_run (by decide +kernel)

def box19941_24_gram371 : Tree 12 := .split 3 0x93b854b1b941 3 11 (-94769787918477) box19941_24_gram372 box19941_24_gram377
private theorem box19941_24_gram371_checked : box19941_24_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram370_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram371_run box19941_24_gram371_left_eq box19941_24_gram371_right_eq box19941_24_gram372_checked box19941_24_gram377_checked

private theorem box19941_24_gram378_run : box19941_24_gram370_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram370_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram370_right

private def box19941_24_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram370_right 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram378_left : Option (Grid 12) := box19941_24_gram378_leftRows.map Grid.ofRows
private theorem box19941_24_gram378_left_eq : splitChild? row19941Orientation.signs box19941_24_gram370_right 0 0 3 11 (-94769787918477) false = box19941_24_gram378_left := by decide +kernel

private def box19941_24_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram370_right 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram378_right : Option (Grid 12) := box19941_24_gram378_rightRows.map Grid.ofRows
private theorem box19941_24_gram378_right_eq : splitChild? row19941Orientation.signs box19941_24_gram370_right 0 0 3 11 (-94769787918477) true = box19941_24_gram378_right := by decide +kernel

private def box19941_24_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram378_left.bind (run row19941Orientation.signs 21 0xb1a7b794a19471949784a9749174b741974174ba97b4b7a4b783874174ba84b9b7a4b97474ba81b3b731))).map Grid.toRows)
private def box19941_24_gram379_run0 : Option (Grid 12) := box19941_24_gram379_run0Rows.map Grid.ofRows
private theorem box19941_24_gram379_run0_eq : (box19941_24_gram378_left.bind (run row19941Orientation.signs 21 0xb1a7b794a19471949784a9749174b741974174ba97b4b7a4b783874174ba84b9b7a4b97474ba81b3b731)) = box19941_24_gram379_run0 := by decide +kernel

private theorem box19941_24_gram379_run : box19941_24_gram378_left.bind (run row19941Orientation.signs 21 0xb1a7b794a19471949784a9749174b741974174ba97b4b7a4b783874174ba84b9b7a4b97474ba81b3b731) = box19941_24_gram379_run0 :=
  box19941_24_gram379_run0_eq

def box19941_24_gram379 : Tree 12 := .close 21 0xb1a7b794a19471949784a9749174b741974174ba97b4b7a4b783874174ba84b9b7a4b97474ba81b3b731
private theorem box19941_24_gram379_checked : box19941_24_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram378_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram379_run (by decide +kernel)

private theorem box19941_24_gram380_run : box19941_24_gram378_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram378_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram378_right

private def box19941_24_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram378_right 0 0 4 11 (185678623163833) false).map Grid.toRows)
private def box19941_24_gram380_left : Option (Grid 12) := box19941_24_gram380_leftRows.map Grid.ofRows
private theorem box19941_24_gram380_left_eq : splitChild? row19941Orientation.signs box19941_24_gram378_right 0 0 4 11 (185678623163833) false = box19941_24_gram380_left := by decide +kernel

private def box19941_24_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram378_right 0 0 4 11 (185678623163833) true).map Grid.toRows)
private def box19941_24_gram380_right : Option (Grid 12) := box19941_24_gram380_rightRows.map Grid.ofRows
private theorem box19941_24_gram380_right_eq : splitChild? row19941Orientation.signs box19941_24_gram378_right 0 0 4 11 (185678623163833) true = box19941_24_gram380_right := by decide +kernel

private def box19941_24_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram380_left.bind (run row19941Orientation.signs 1 0x91b4))).map Grid.toRows)
private def box19941_24_gram381_run0 : Option (Grid 12) := box19941_24_gram381_run0Rows.map Grid.ofRows
private theorem box19941_24_gram381_run0_eq : (box19941_24_gram380_left.bind (run row19941Orientation.signs 1 0x91b4)) = box19941_24_gram381_run0 := by decide +kernel

private theorem box19941_24_gram381_run : box19941_24_gram380_left.bind (run row19941Orientation.signs 1 0x91b4) = box19941_24_gram381_run0 :=
  box19941_24_gram381_run0_eq

private def box19941_24_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram381_run0 0 0 1 11 (96198493126760) false).map Grid.toRows)
private def box19941_24_gram381_left : Option (Grid 12) := box19941_24_gram381_leftRows.map Grid.ofRows
private theorem box19941_24_gram381_left_eq : splitChild? row19941Orientation.signs box19941_24_gram381_run0 0 0 1 11 (96198493126760) false = box19941_24_gram381_left := by decide +kernel

private def box19941_24_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram381_run0 0 0 1 11 (96198493126760) true).map Grid.toRows)
private def box19941_24_gram381_right : Option (Grid 12) := box19941_24_gram381_rightRows.map Grid.ofRows
private theorem box19941_24_gram381_right_eq : splitChild? row19941Orientation.signs box19941_24_gram381_run0 0 0 1 11 (96198493126760) true = box19941_24_gram381_right := by decide +kernel

private def box19941_24_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram381_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_24_gram382_run0 : Option (Grid 12) := box19941_24_gram382_run0Rows.map Grid.ofRows
private theorem box19941_24_gram382_run0_eq : (box19941_24_gram381_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_24_gram382_run0 := by decide +kernel

private theorem box19941_24_gram382_run : box19941_24_gram381_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_24_gram382_run0 :=
  box19941_24_gram382_run0_eq

def box19941_24_gram382 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_24_gram382_checked : box19941_24_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram381_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram382_run (by decide +kernel)

private def box19941_24_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram381_right.bind (run row19941Orientation.signs 7 0xb974b7a1b741974174baa1b4b731))).map Grid.toRows)
private def box19941_24_gram383_run0 : Option (Grid 12) := box19941_24_gram383_run0Rows.map Grid.ofRows
private theorem box19941_24_gram383_run0_eq : (box19941_24_gram381_right.bind (run row19941Orientation.signs 7 0xb974b7a1b741974174baa1b4b731)) = box19941_24_gram383_run0 := by decide +kernel

private theorem box19941_24_gram383_run : box19941_24_gram381_right.bind (run row19941Orientation.signs 7 0xb974b7a1b741974174baa1b4b731) = box19941_24_gram383_run0 :=
  box19941_24_gram383_run0_eq

def box19941_24_gram383 : Tree 12 := .close 7 0xb974b7a1b741974174baa1b4b731
private theorem box19941_24_gram383_checked : box19941_24_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram381_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram383_run (by decide +kernel)

def box19941_24_gram381 : Tree 12 := .split 1 0x91b4 1 11 (96198493126760) box19941_24_gram382 box19941_24_gram383
private theorem box19941_24_gram381_checked : box19941_24_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram380_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram381_run box19941_24_gram381_left_eq box19941_24_gram381_right_eq box19941_24_gram382_checked box19941_24_gram383_checked

private def box19941_24_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram380_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_24_gram384_run0 : Option (Grid 12) := box19941_24_gram384_run0Rows.map Grid.ofRows
private theorem box19941_24_gram384_run0_eq : (box19941_24_gram380_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_24_gram384_run0 := by decide +kernel

private theorem box19941_24_gram384_run : box19941_24_gram380_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_24_gram384_run0 :=
  box19941_24_gram384_run0_eq

def box19941_24_gram384 : Tree 12 := .close 1 0xb084
private theorem box19941_24_gram384_checked : box19941_24_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram380_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram384_run (by decide +kernel)

def box19941_24_gram380 : Tree 12 := .split 0 0x0 4 11 (185678623163833) box19941_24_gram381 box19941_24_gram384
private theorem box19941_24_gram380_checked : box19941_24_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram378_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram380_run box19941_24_gram380_left_eq box19941_24_gram380_right_eq box19941_24_gram381_checked box19941_24_gram384_checked

def box19941_24_gram378 : Tree 12 := .split 0 0x0 3 11 (-94769787918477) box19941_24_gram379 box19941_24_gram380
private theorem box19941_24_gram378_checked : box19941_24_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram370_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram378_run box19941_24_gram378_left_eq box19941_24_gram378_right_eq box19941_24_gram379_checked box19941_24_gram380_checked

def box19941_24_gram370 : Tree 12 := .split 2 0x91b4b1a4 1 11 (74899989523705) box19941_24_gram371 box19941_24_gram378
private theorem box19941_24_gram370_checked : box19941_24_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram350_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram370_run box19941_24_gram370_left_eq box19941_24_gram370_right_eq box19941_24_gram371_checked box19941_24_gram378_checked

def box19941_24_gram350 : Tree 12 := .split 0 0x0 4 11 (162951414352494) box19941_24_gram351 box19941_24_gram370
private theorem box19941_24_gram350_checked : box19941_24_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram350_run box19941_24_gram350_left_eq box19941_24_gram350_right_eq box19941_24_gram351_checked box19941_24_gram370_checked

private theorem box19941_24_gram385_run : box19941_24_gram349_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram349_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram349_right

private def box19941_24_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram349_right 0 0 4 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram385_left : Option (Grid 12) := box19941_24_gram385_leftRows.map Grid.ofRows
private theorem box19941_24_gram385_left_eq : splitChild? row19941Orientation.signs box19941_24_gram349_right 0 0 4 11 (162951414352494) false = box19941_24_gram385_left := by decide +kernel

private def box19941_24_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram349_right 0 0 4 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram385_right : Option (Grid 12) := box19941_24_gram385_rightRows.map Grid.ofRows
private theorem box19941_24_gram385_right_eq : splitChild? row19941Orientation.signs box19941_24_gram349_right 0 0 4 11 (162951414352494) true = box19941_24_gram385_right := by decide +kernel

private theorem box19941_24_gram386_run : box19941_24_gram385_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram385_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram385_left

private def box19941_24_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram385_left 0 0 1 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram386_left : Option (Grid 12) := box19941_24_gram386_leftRows.map Grid.ofRows
private theorem box19941_24_gram386_left_eq : splitChild? row19941Orientation.signs box19941_24_gram385_left 0 0 1 11 (72042579107136) false = box19941_24_gram386_left := by decide +kernel

private def box19941_24_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram385_left 0 0 1 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram386_right : Option (Grid 12) := box19941_24_gram386_rightRows.map Grid.ofRows
private theorem box19941_24_gram386_right_eq : splitChild? row19941Orientation.signs box19941_24_gram385_left 0 0 1 11 (72042579107136) true = box19941_24_gram386_right := by decide +kernel

private def box19941_24_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram386_left.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_24_gram387_run0 : Option (Grid 12) := box19941_24_gram387_run0Rows.map Grid.ofRows
private theorem box19941_24_gram387_run0_eq : (box19941_24_gram386_left.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_24_gram387_run0 := by decide +kernel

private theorem box19941_24_gram387_run : box19941_24_gram386_left.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_24_gram387_run0 :=
  box19941_24_gram387_run0_eq

def box19941_24_gram387 : Tree 12 := .close 3 0xb253b352b231
private theorem box19941_24_gram387_checked : box19941_24_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram386_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram387_run (by decide +kernel)

private def box19941_24_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram386_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251))).map Grid.toRows)
private def box19941_24_gram388_run0 : Option (Grid 12) := box19941_24_gram388_run0Rows.map Grid.ofRows
private theorem box19941_24_gram388_run0_eq : (box19941_24_gram386_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251)) = box19941_24_gram388_run0 := by decide +kernel

private theorem box19941_24_gram388_run : box19941_24_gram386_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251) = box19941_24_gram388_run0 :=
  box19941_24_gram388_run0_eq

def box19941_24_gram388 : Tree 12 := .close 7 0xb152b2312130321021b5b253b251
private theorem box19941_24_gram388_checked : box19941_24_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram386_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram388_run (by decide +kernel)

def box19941_24_gram386 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram387 box19941_24_gram388
private theorem box19941_24_gram386_checked : box19941_24_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram385_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram386_run box19941_24_gram386_left_eq box19941_24_gram386_right_eq box19941_24_gram387_checked box19941_24_gram388_checked

private def box19941_24_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram385_right.bind (run row19941Orientation.signs 15 0x21535362653232b12130321021b5b253b240b0844231403184b943b8b9a4))).map Grid.toRows)
private def box19941_24_gram389_run0 : Option (Grid 12) := box19941_24_gram389_run0Rows.map Grid.ofRows
private theorem box19941_24_gram389_run0_eq : (box19941_24_gram385_right.bind (run row19941Orientation.signs 15 0x21535362653232b12130321021b5b253b240b0844231403184b943b8b9a4)) = box19941_24_gram389_run0 := by decide +kernel

private theorem box19941_24_gram389_run : box19941_24_gram385_right.bind (run row19941Orientation.signs 15 0x21535362653232b12130321021b5b253b240b0844231403184b943b8b9a4) = box19941_24_gram389_run0 :=
  box19941_24_gram389_run0_eq

def box19941_24_gram389 : Tree 12 := .close 15 0x21535362653232b12130321021b5b253b240b0844231403184b943b8b9a4
private theorem box19941_24_gram389_checked : box19941_24_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram389_run (by decide +kernel)

def box19941_24_gram385 : Tree 12 := .split 0 0x0 4 11 (162951414352494) box19941_24_gram386 box19941_24_gram389
private theorem box19941_24_gram385_checked : box19941_24_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram349_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram385_run box19941_24_gram385_left_eq box19941_24_gram385_right_eq box19941_24_gram386_checked box19941_24_gram389_checked

def box19941_24_gram349 : Tree 12 := .split 0 0x0 3 11 (-72042579107137) box19941_24_gram350 box19941_24_gram385
theorem box19941_24_gram349_checked : box19941_24_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram221_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram349_run box19941_24_gram349_left_eq box19941_24_gram349_right_eq box19941_24_gram350_checked box19941_24_gram385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

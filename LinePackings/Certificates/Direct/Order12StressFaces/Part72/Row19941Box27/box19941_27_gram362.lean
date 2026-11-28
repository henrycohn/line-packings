module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram198_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_27_gram362_run0 : Option (Grid 12) := box19941_27_gram362_run0Rows.map Grid.ofRows
private theorem box19941_27_gram362_run0_eq : (box19941_27_gram198_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_27_gram362_run0 := by decide +kernel

private theorem box19941_27_gram362_run : box19941_27_gram198_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_27_gram362_run0 :=
  box19941_27_gram362_run0_eq

private def box19941_27_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram362_run0 0 0 1 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram362_left : Option (Grid 12) := box19941_27_gram362_leftRows.map Grid.ofRows
private theorem box19941_27_gram362_left_eq : splitChild? row19941Orientation.signs box19941_27_gram362_run0 0 0 1 11 (73412560012546) false = box19941_27_gram362_left := by decide +kernel

private def box19941_27_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram362_run0 0 0 1 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram362_right : Option (Grid 12) := box19941_27_gram362_rightRows.map Grid.ofRows
private theorem box19941_27_gram362_right_eq : splitChild? row19941Orientation.signs box19941_27_gram362_run0 0 0 1 11 (73412560012546) true = box19941_27_gram362_right := by decide +kernel

private def box19941_27_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram362_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_27_gram363_run0 : Option (Grid 12) := box19941_27_gram363_run0Rows.map Grid.ofRows
private theorem box19941_27_gram363_run0_eq : (box19941_27_gram362_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_27_gram363_run0 := by decide +kernel

private theorem box19941_27_gram363_run : box19941_27_gram362_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_27_gram363_run0 :=
  box19941_27_gram363_run0_eq

def box19941_27_gram363 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_27_gram363_checked : box19941_27_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram362_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram363_run (by decide +kernel)

private def box19941_27_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram362_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_27_gram364_run0 : Option (Grid 12) := box19941_27_gram364_run0Rows.map Grid.ofRows
private theorem box19941_27_gram364_run0_eq : (box19941_27_gram362_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_27_gram364_run0 := by decide +kernel

private theorem box19941_27_gram364_run : box19941_27_gram362_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_27_gram364_run0 :=
  box19941_27_gram364_run0_eq

private def box19941_27_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram364_run0 0 0 4 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram364_left : Option (Grid 12) := box19941_27_gram364_leftRows.map Grid.ofRows
private theorem box19941_27_gram364_left_eq : splitChild? row19941Orientation.signs box19941_27_gram364_run0 0 0 4 11 (73412560012546) false = box19941_27_gram364_left := by decide +kernel

private def box19941_27_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram364_run0 0 0 4 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram364_right : Option (Grid 12) := box19941_27_gram364_rightRows.map Grid.ofRows
private theorem box19941_27_gram364_right_eq : splitChild? row19941Orientation.signs box19941_27_gram364_run0 0 0 4 11 (73412560012546) true = box19941_27_gram364_right := by decide +kernel

private def box19941_27_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram364_left.bind (run row19941Orientation.signs 9 0xb031b154b05454b3b453b04343b143ba54b1))).map Grid.toRows)
private def box19941_27_gram365_run0 : Option (Grid 12) := box19941_27_gram365_run0Rows.map Grid.ofRows
private theorem box19941_27_gram365_run0_eq : (box19941_27_gram364_left.bind (run row19941Orientation.signs 9 0xb031b154b05454b3b453b04343b143ba54b1)) = box19941_27_gram365_run0 := by decide +kernel

private theorem box19941_27_gram365_run : box19941_27_gram364_left.bind (run row19941Orientation.signs 9 0xb031b154b05454b3b453b04343b143ba54b1) = box19941_27_gram365_run0 :=
  box19941_27_gram365_run0_eq

def box19941_27_gram365 : Tree 12 := .close 9 0xb031b154b05454b3b453b04343b143ba54b1
private theorem box19941_27_gram365_checked : box19941_27_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram364_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram365_run (by decide +kernel)

private theorem box19941_27_gram366_run : box19941_27_gram364_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram364_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram364_right

private def box19941_27_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram364_right 0 0 3 11 (-50821322375376) false).map Grid.toRows)
private def box19941_27_gram366_left : Option (Grid 12) := box19941_27_gram366_leftRows.map Grid.ofRows
private theorem box19941_27_gram366_left_eq : splitChild? row19941Orientation.signs box19941_27_gram364_right 0 0 3 11 (-50821322375376) false = box19941_27_gram366_left := by decide +kernel

private def box19941_27_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram364_right 0 0 3 11 (-50821322375376) true).map Grid.toRows)
private def box19941_27_gram366_right : Option (Grid 12) := box19941_27_gram366_rightRows.map Grid.ofRows
private theorem box19941_27_gram366_right_eq : splitChild? row19941Orientation.signs box19941_27_gram364_right 0 0 3 11 (-50821322375376) true = box19941_27_gram366_right := by decide +kernel

private def box19941_27_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram366_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253))).map Grid.toRows)
private def box19941_27_gram367_run0 : Option (Grid 12) := box19941_27_gram367_run0Rows.map Grid.ofRows
private theorem box19941_27_gram367_run0_eq : (box19941_27_gram366_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253)) = box19941_27_gram367_run0 := by decide +kernel

private theorem box19941_27_gram367_run : box19941_27_gram366_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253) = box19941_27_gram367_run0 :=
  box19941_27_gram367_run0_eq

def box19941_27_gram367 : Tree 12 := .close 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253
private theorem box19941_27_gram367_checked : box19941_27_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram366_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram367_run (by decide +kernel)

private def box19941_27_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram366_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram368_run0 : Option (Grid 12) := box19941_27_gram368_run0Rows.map Grid.ofRows
private theorem box19941_27_gram368_run0_eq : (box19941_27_gram366_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram368_run0 := by decide +kernel

private theorem box19941_27_gram368_run : box19941_27_gram366_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram368_run0 :=
  box19941_27_gram368_run0_eq

def box19941_27_gram368 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram368_checked : box19941_27_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram366_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram368_run (by decide +kernel)

def box19941_27_gram366 : Tree 12 := .split 0 0x0 3 11 (-50821322375376) box19941_27_gram367 box19941_27_gram368
private theorem box19941_27_gram366_checked : box19941_27_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram366_run box19941_27_gram366_left_eq box19941_27_gram366_right_eq box19941_27_gram367_checked box19941_27_gram368_checked

def box19941_27_gram364 : Tree 12 := .split 2 0xb251b051 4 11 (73412560012546) box19941_27_gram365 box19941_27_gram366
private theorem box19941_27_gram364_checked : box19941_27_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram362_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram364_run box19941_27_gram364_left_eq box19941_27_gram364_right_eq box19941_27_gram365_checked box19941_27_gram366_checked

def box19941_27_gram362 : Tree 12 := .split 1 0xb083 1 11 (73412560012546) box19941_27_gram363 box19941_27_gram364
theorem box19941_27_gram362_checked : box19941_27_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram362_run box19941_27_gram362_left_eq box19941_27_gram362_right_eq box19941_27_gram363_checked box19941_27_gram364_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

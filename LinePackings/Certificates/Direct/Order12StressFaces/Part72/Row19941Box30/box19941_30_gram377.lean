module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram377_run : box19941_30_gram307_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram307_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram307_right

private def box19941_30_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_right 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram377_left : Option (Grid 12) := box19941_30_gram377_leftRows.map Grid.ofRows
private theorem box19941_30_gram377_left_eq : splitChild? row19941Orientation.signs box19941_30_gram307_right 0 0 4 11 (52331092921398) false = box19941_30_gram377_left := by decide +kernel

private def box19941_30_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_right 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram377_right : Option (Grid 12) := box19941_30_gram377_rightRows.map Grid.ofRows
private theorem box19941_30_gram377_right_eq : splitChild? row19941Orientation.signs box19941_30_gram307_right 0 0 4 11 (52331092921398) true = box19941_30_gram377_right := by decide +kernel

private def box19941_30_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram377_left.bind (run row19941Orientation.signs 19 0x5362653253416520632063a7a3b5a5b4a3b453b450b454b3b453b04343b1543143ba43b554b1))).map Grid.toRows)
private def box19941_30_gram378_run0 : Option (Grid 12) := box19941_30_gram378_run0Rows.map Grid.ofRows
private theorem box19941_30_gram378_run0_eq : (box19941_30_gram377_left.bind (run row19941Orientation.signs 19 0x5362653253416520632063a7a3b5a5b4a3b453b450b454b3b453b04343b1543143ba43b554b1)) = box19941_30_gram378_run0 := by decide +kernel

private theorem box19941_30_gram378_run : box19941_30_gram377_left.bind (run row19941Orientation.signs 19 0x5362653253416520632063a7a3b5a5b4a3b453b450b454b3b453b04343b1543143ba43b554b1) = box19941_30_gram378_run0 :=
  box19941_30_gram378_run0_eq

def box19941_30_gram378 : Tree 12 := .close 19 0x5362653253416520632063a7a3b5a5b4a3b453b450b454b3b453b04343b1543143ba43b554b1
private theorem box19941_30_gram378_checked : box19941_30_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram377_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram378_run (by decide +kernel)

private def box19941_30_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram377_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1))).map Grid.toRows)
private def box19941_30_gram379_run0 : Option (Grid 12) := box19941_30_gram379_run0Rows.map Grid.ofRows
private theorem box19941_30_gram379_run0_eq : (box19941_30_gram377_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1)) = box19941_30_gram379_run0 := by decide +kernel

private theorem box19941_30_gram379_run : box19941_30_gram377_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1) = box19941_30_gram379_run0 :=
  box19941_30_gram379_run0_eq

private def box19941_30_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram379_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram379_left : Option (Grid 12) := box19941_30_gram379_leftRows.map Grid.ofRows
private theorem box19941_30_gram379_left_eq : splitChild? row19941Orientation.signs box19941_30_gram379_run0 0 0 1 11 (86013174373092) false = box19941_30_gram379_left := by decide +kernel

private def box19941_30_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram379_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram379_right : Option (Grid 12) := box19941_30_gram379_rightRows.map Grid.ofRows
private theorem box19941_30_gram379_right_eq : splitChild? row19941Orientation.signs box19941_30_gram379_run0 0 0 1 11 (86013174373092) true = box19941_30_gram379_right := by decide +kernel

private def box19941_30_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram379_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram380_run0 : Option (Grid 12) := box19941_30_gram380_run0Rows.map Grid.ofRows
private theorem box19941_30_gram380_run0_eq : (box19941_30_gram379_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram380_run0 := by decide +kernel

private theorem box19941_30_gram380_run : box19941_30_gram379_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram380_run0 :=
  box19941_30_gram380_run0_eq

def box19941_30_gram380 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram380_checked : box19941_30_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram379_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram380_run (by decide +kernel)

private def box19941_30_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram379_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051))).map Grid.toRows)
private def box19941_30_gram381_run0 : Option (Grid 12) := box19941_30_gram381_run0Rows.map Grid.ofRows
private theorem box19941_30_gram381_run0_eq : (box19941_30_gram379_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051)) = box19941_30_gram381_run0 := by decide +kernel

private theorem box19941_30_gram381_run : box19941_30_gram379_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051) = box19941_30_gram381_run0 :=
  box19941_30_gram381_run0_eq

def box19941_30_gram381 : Tree 12 := .close 4 0x10b3b04343b1b051
private theorem box19941_30_gram381_checked : box19941_30_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram381_run (by decide +kernel)

def box19941_30_gram379 : Tree 12 := .split 4 0xb04343ba43b554b1 1 11 (86013174373092) box19941_30_gram380 box19941_30_gram381
private theorem box19941_30_gram379_checked : box19941_30_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram377_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram379_run box19941_30_gram379_left_eq box19941_30_gram379_right_eq box19941_30_gram380_checked box19941_30_gram381_checked

def box19941_30_gram377 : Tree 12 := .split 0 0x0 4 11 (52331092921398) box19941_30_gram378 box19941_30_gram379
theorem box19941_30_gram377_checked : box19941_30_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram307_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram377_run box19941_30_gram377_left_eq box19941_30_gram377_right_eq box19941_30_gram378_checked box19941_30_gram379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

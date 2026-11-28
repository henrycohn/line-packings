module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram371_run : box19941_31_gram297_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram297_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram297_right

private def box19941_31_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_right 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram371_left : Option (Grid 12) := box19941_31_gram371_leftRows.map Grid.ofRows
private theorem box19941_31_gram371_left_eq : splitChild? row19941Orientation.signs box19941_31_gram297_right 0 0 4 11 (52835198318171) false = box19941_31_gram371_left := by decide +kernel

private def box19941_31_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_right 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram371_right : Option (Grid 12) := box19941_31_gram371_rightRows.map Grid.ofRows
private theorem box19941_31_gram371_right_eq : splitChild? row19941Orientation.signs box19941_31_gram297_right 0 0 4 11 (52835198318171) true = box19941_31_gram371_right := by decide +kernel

private def box19941_31_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram371_left.bind (run row19941Orientation.signs 32 0xb1a5a5b4a1b4a5b354b3b453b1535362653243b14351b341534154316520321063a7a3b543b5a5b4a3b453b450b454b3b4532153b04343b143515341543143ba54b1))).map Grid.toRows)
private def box19941_31_gram372_run0 : Option (Grid 12) := box19941_31_gram372_run0Rows.map Grid.ofRows
private theorem box19941_31_gram372_run0_eq : (box19941_31_gram371_left.bind (run row19941Orientation.signs 32 0xb1a5a5b4a1b4a5b354b3b453b1535362653243b14351b341534154316520321063a7a3b543b5a5b4a3b453b450b454b3b4532153b04343b143515341543143ba54b1)) = box19941_31_gram372_run0 := by decide +kernel

private def box19941_31_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram372_run0.bind (run row19941Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box19941_31_gram372_run32 : Option (Grid 12) := box19941_31_gram372_run32Rows.map Grid.ofRows
private theorem box19941_31_gram372_run32_eq : (box19941_31_gram372_run0.bind (run row19941Orientation.signs 1 0xb1a5)) = box19941_31_gram372_run32 := by decide +kernel

private theorem box19941_31_gram372_run : box19941_31_gram371_left.bind (run row19941Orientation.signs 33 0xb1a5a5b4a1b4a5b354b3b453b1535362653243b14351b341534154316520321063a7a3b543b5a5b4a3b453b450b454b3b4532153b04343b143515341543143ba54b1) = box19941_31_gram372_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb1a5a5b4a1b4a5b354b3b453b1535362653243b14351b341534154316520321063a7a3b543b5a5b4a3b453b450b454b3b4532153b04343b143515341543143ba54b1 box19941_31_gram372_run0_eq (box19941_31_gram372_run32_eq)

def box19941_31_gram372 : Tree 12 := .close 33 0xb1a5a5b4a1b4a5b354b3b453b1535362653243b14351b341534154316520321063a7a3b543b5a5b4a3b453b450b454b3b4532153b04343b143515341543143ba54b1
private theorem box19941_31_gram372_checked : box19941_31_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram371_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram372_run (by decide +kernel)

private def box19941_31_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram371_right.bind (run row19941Orientation.signs 4 0xb043435143ba54b1))).map Grid.toRows)
private def box19941_31_gram373_run0 : Option (Grid 12) := box19941_31_gram373_run0Rows.map Grid.ofRows
private theorem box19941_31_gram373_run0_eq : (box19941_31_gram371_right.bind (run row19941Orientation.signs 4 0xb043435143ba54b1)) = box19941_31_gram373_run0 := by decide +kernel

private theorem box19941_31_gram373_run : box19941_31_gram371_right.bind (run row19941Orientation.signs 4 0xb043435143ba54b1) = box19941_31_gram373_run0 :=
  box19941_31_gram373_run0_eq

private def box19941_31_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram373_run0 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram373_left : Option (Grid 12) := box19941_31_gram373_leftRows.map Grid.ofRows
private theorem box19941_31_gram373_left_eq : splitChild? row19941Orientation.signs box19941_31_gram373_run0 0 0 1 11 (86448839603442) false = box19941_31_gram373_left := by decide +kernel

private def box19941_31_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram373_run0 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram373_right : Option (Grid 12) := box19941_31_gram373_rightRows.map Grid.ofRows
private theorem box19941_31_gram373_right_eq : splitChild? row19941Orientation.signs box19941_31_gram373_run0 0 0 1 11 (86448839603442) true = box19941_31_gram373_right := by decide +kernel

private def box19941_31_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram373_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram374_run0 : Option (Grid 12) := box19941_31_gram374_run0Rows.map Grid.ofRows
private theorem box19941_31_gram374_run0_eq : (box19941_31_gram373_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram374_run0 := by decide +kernel

private theorem box19941_31_gram374_run : box19941_31_gram373_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram374_run0 :=
  box19941_31_gram374_run0_eq

def box19941_31_gram374 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram374_checked : box19941_31_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram373_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram374_run (by decide +kernel)

private def box19941_31_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram373_right.bind (run row19941Orientation.signs 10 0x51b3b15353b1b341534143b054b3b04343b1b051))).map Grid.toRows)
private def box19941_31_gram375_run0 : Option (Grid 12) := box19941_31_gram375_run0Rows.map Grid.ofRows
private theorem box19941_31_gram375_run0_eq : (box19941_31_gram373_right.bind (run row19941Orientation.signs 10 0x51b3b15353b1b341534143b054b3b04343b1b051)) = box19941_31_gram375_run0 := by decide +kernel

private theorem box19941_31_gram375_run : box19941_31_gram373_right.bind (run row19941Orientation.signs 10 0x51b3b15353b1b341534143b054b3b04343b1b051) = box19941_31_gram375_run0 :=
  box19941_31_gram375_run0_eq

def box19941_31_gram375 : Tree 12 := .close 10 0x51b3b15353b1b341534143b054b3b04343b1b051
private theorem box19941_31_gram375_checked : box19941_31_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram373_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram375_run (by decide +kernel)

def box19941_31_gram373 : Tree 12 := .split 4 0xb043435143ba54b1 1 11 (86448839603442) box19941_31_gram374 box19941_31_gram375
private theorem box19941_31_gram373_checked : box19941_31_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram371_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram373_run box19941_31_gram373_left_eq box19941_31_gram373_right_eq box19941_31_gram374_checked box19941_31_gram375_checked

def box19941_31_gram371 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram372 box19941_31_gram373
theorem box19941_31_gram371_checked : box19941_31_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram297_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram371_run box19941_31_gram371_left_eq box19941_31_gram371_right_eq box19941_31_gram372_checked box19941_31_gram373_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

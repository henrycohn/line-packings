module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1851_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a471a3713271))).map Grid.toRows)
private def box27686_29_gram1852_run0 : Option (Grid 12) := box27686_29_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1852_run0_eq : (box27686_29_gram1851_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a471a3713271)) = box27686_29_gram1852_run0 := by decide +kernel

private theorem box27686_29_gram1852_run : box27686_29_gram1851_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a471a3713271) = box27686_29_gram1852_run0 :=
  box27686_29_gram1852_run0_eq

private def box27686_29_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1852_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram1852_left : Option (Grid 12) := box27686_29_gram1852_leftRows.map Grid.ofRows
private theorem box27686_29_gram1852_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1852_run0 0 0 3 7 (103608754035414) false = box27686_29_gram1852_left := by decide +kernel

private def box27686_29_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1852_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram1852_right : Option (Grid 12) := box27686_29_gram1852_rightRows.map Grid.ofRows
private theorem box27686_29_gram1852_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1852_run0 0 0 3 7 (103608754035414) true = box27686_29_gram1852_right := by decide +kernel

private def box27686_29_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1852_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram1853_run0 : Option (Grid 12) := box27686_29_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1853_run0_eq : (box27686_29_gram1852_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram1853_run0 := by decide +kernel

private theorem box27686_29_gram1853_run : box27686_29_gram1852_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram1853_run0 :=
  box27686_29_gram1853_run0_eq

private def box27686_29_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1853_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram1853_left : Option (Grid 12) := box27686_29_gram1853_leftRows.map Grid.ofRows
private theorem box27686_29_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1853_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1853_left := by decide +kernel

private def box27686_29_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1853_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram1853_right : Option (Grid 12) := box27686_29_gram1853_rightRows.map Grid.ofRows
private theorem box27686_29_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1853_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1853_right := by decide +kernel

private def box27686_29_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1853_left.bind (run row27686Orientation.signs 11 0x87a187318193917497839183817391809830807387a1))).map Grid.toRows)
private def box27686_29_gram1854_run0 : Option (Grid 12) := box27686_29_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1854_run0_eq : (box27686_29_gram1853_left.bind (run row27686Orientation.signs 11 0x87a187318193917497839183817391809830807387a1)) = box27686_29_gram1854_run0 := by decide +kernel

private theorem box27686_29_gram1854_run : box27686_29_gram1853_left.bind (run row27686Orientation.signs 11 0x87a187318193917497839183817391809830807387a1) = box27686_29_gram1854_run0 :=
  box27686_29_gram1854_run0_eq

def box27686_29_gram1854 : Tree 12 := .close 11 0x87a187318193917497839183817391809830807387a1
private theorem box27686_29_gram1854_checked : box27686_29_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1853_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1854_run (by decide +kernel)

private def box27686_29_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1853_right.bind (run row27686Orientation.signs 23 0x87a18731719481939783817387a1917497839183817387a18731819391738173917497839830807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1855_run0 : Option (Grid 12) := box27686_29_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1855_run0_eq : (box27686_29_gram1853_right.bind (run row27686Orientation.signs 23 0x87a18731719481939783817387a1917497839183817387a18731819391738173917497839830807387a187a3a371)) = box27686_29_gram1855_run0 := by decide +kernel

private theorem box27686_29_gram1855_run : box27686_29_gram1853_right.bind (run row27686Orientation.signs 23 0x87a18731719481939783817387a1917497839183817387a18731819391738173917497839830807387a187a3a371) = box27686_29_gram1855_run0 :=
  box27686_29_gram1855_run0_eq

def box27686_29_gram1855 : Tree 12 := .close 23 0x87a18731719481939783817387a1917497839183817387a18731819391738173917497839830807387a187a3a371
private theorem box27686_29_gram1855_checked : box27686_29_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1853_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1855_run (by decide +kernel)

def box27686_29_gram1853 : Tree 12 := .split 1 0x7031 1 10 (85577842500922) box27686_29_gram1854 box27686_29_gram1855
private theorem box27686_29_gram1853_checked : box27686_29_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1852_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1853_run box27686_29_gram1853_left_eq box27686_29_gram1853_right_eq box27686_29_gram1854_checked box27686_29_gram1855_checked

private def box27686_29_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1852_right.bind (run row27686Orientation.signs 32 0x71a88174817387a1873184909840819371838173807387a1408184719031917497839183817387a187318193917381739174978387a18490983084a78173807387a187a282a1a2718273213032102130327187317031))).map Grid.toRows)
private def box27686_29_gram1856_run0 : Option (Grid 12) := box27686_29_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1856_run0_eq : (box27686_29_gram1852_right.bind (run row27686Orientation.signs 32 0x71a88174817387a1873184909840819371838173807387a1408184719031917497839183817387a187318193917381739174978387a18490983084a78173807387a187a282a1a2718273213032102130327187317031)) = box27686_29_gram1856_run0 := by decide +kernel

private def box27686_29_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1856_run0.bind (run row27686Orientation.signs 11 0x71a88174817387a18731849098408193718381738073))).map Grid.toRows)
private def box27686_29_gram1856_run32 : Option (Grid 12) := box27686_29_gram1856_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1856_run32_eq : (box27686_29_gram1856_run0.bind (run row27686Orientation.signs 11 0x71a88174817387a18731849098408193718381738073)) = box27686_29_gram1856_run32 := by decide +kernel

private theorem box27686_29_gram1856_run : box27686_29_gram1852_right.bind (run row27686Orientation.signs 43 0x71a88174817387a1873184909840819371838173807387a1408184719031917497839183817387a187318193917381739174978387a18490983084a78173807387a187a282a1a2718273213032102130327187317031) = box27686_29_gram1856_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x71a88174817387a1873184909840819371838173807387a1408184719031917497839183817387a187318193917381739174978387a18490983084a78173807387a187a282a1a2718273213032102130327187317031 box27686_29_gram1856_run0_eq (box27686_29_gram1856_run32_eq)

def box27686_29_gram1856 : Tree 12 := .close 43 0x71a88174817387a1873184909840819371838173807387a1408184719031917497839183817387a187318193917381739174978387a18490983084a78173807387a187a282a1a2718273213032102130327187317031
private theorem box27686_29_gram1856_checked : box27686_29_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1852_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1856_run (by decide +kernel)

def box27686_29_gram1852 : Tree 12 := .split 7 0x3210a27321303210a471a3713271 3 7 (103608754035414) box27686_29_gram1853 box27686_29_gram1856
theorem box27686_29_gram1852_checked : box27686_29_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1851_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1852_run box27686_29_gram1852_left_eq box27686_29_gram1852_right_eq box27686_29_gram1853_checked box27686_29_gram1856_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

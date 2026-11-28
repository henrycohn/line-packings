module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram122_run : box19941_15_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram2_right

private def box19941_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_right 0 0 1 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram122_left : Option (Grid 12) := box19941_15_gram122_leftRows.map Grid.ofRows
private theorem box19941_15_gram122_left_eq : splitChild? row19941Orientation.signs box19941_15_gram2_right 0 0 1 11 (67952274218334) false = box19941_15_gram122_left := by decide +kernel

private def box19941_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_right 0 0 1 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram122_right : Option (Grid 12) := box19941_15_gram122_rightRows.map Grid.ofRows
private theorem box19941_15_gram122_right_eq : splitChild? row19941Orientation.signs box19941_15_gram2_right 0 0 1 11 (67952274218334) true = box19941_15_gram122_right := by decide +kernel

private def box19941_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram122_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_15_gram123_run0 : Option (Grid 12) := box19941_15_gram123_run0Rows.map Grid.ofRows
private theorem box19941_15_gram123_run0_eq : (box19941_15_gram122_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_15_gram123_run0 := by decide +kernel

private theorem box19941_15_gram123_run : box19941_15_gram122_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_15_gram123_run0 :=
  box19941_15_gram123_run0_eq

private def box19941_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram123_run0 0 0 3 11 (-160479671668762) false).map Grid.toRows)
private def box19941_15_gram123_left : Option (Grid 12) := box19941_15_gram123_leftRows.map Grid.ofRows
private theorem box19941_15_gram123_left_eq : splitChild? row19941Orientation.signs box19941_15_gram123_run0 0 0 3 11 (-160479671668762) false = box19941_15_gram123_left := by decide +kernel

private def box19941_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram123_run0 0 0 3 11 (-160479671668762) true).map Grid.toRows)
private def box19941_15_gram123_right : Option (Grid 12) := box19941_15_gram123_rightRows.map Grid.ofRows
private theorem box19941_15_gram123_right_eq : splitChild? row19941Orientation.signs box19941_15_gram123_run0 0 0 3 11 (-160479671668762) true = box19941_15_gram123_right := by decide +kernel

private def box19941_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram123_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731))).map Grid.toRows)
private def box19941_15_gram124_run0 : Option (Grid 12) := box19941_15_gram124_run0Rows.map Grid.ofRows
private theorem box19941_15_gram124_run0_eq : (box19941_15_gram123_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731)) = box19941_15_gram124_run0 := by decide +kernel

private theorem box19941_15_gram124_run : box19941_15_gram123_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731) = box19941_15_gram124_run0 :=
  box19941_15_gram124_run0_eq

def box19941_15_gram124 : Tree 12 := .close 11 0x31202153536232102153536265716375754174bab731
private theorem box19941_15_gram124_checked : box19941_15_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram124_run (by decide +kernel)

private theorem box19941_15_gram125_run : box19941_15_gram123_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram123_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram123_right

private def box19941_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram123_right 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram125_left : Option (Grid 12) := box19941_15_gram125_leftRows.map Grid.ofRows
private theorem box19941_15_gram125_left_eq : splitChild? row19941Orientation.signs box19941_15_gram123_right 0 0 4 11 (160479671668762) false = box19941_15_gram125_left := by decide +kernel

private def box19941_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram123_right 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram125_right : Option (Grid 12) := box19941_15_gram125_rightRows.map Grid.ofRows
private theorem box19941_15_gram125_right_eq : splitChild? row19941Orientation.signs box19941_15_gram123_right 0 0 4 11 (160479671668762) true = box19941_15_gram125_right := by decide +kernel

private def box19941_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram125_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_15_gram126_run0 : Option (Grid 12) := box19941_15_gram126_run0Rows.map Grid.ofRows
private theorem box19941_15_gram126_run0_eq : (box19941_15_gram125_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_15_gram126_run0 := by decide +kernel

private theorem box19941_15_gram126_run : box19941_15_gram125_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_15_gram126_run0 :=
  box19941_15_gram126_run0_eq

private def box19941_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram126_run0 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram126_left : Option (Grid 12) := box19941_15_gram126_leftRows.map Grid.ofRows
private theorem box19941_15_gram126_left_eq : splitChild? row19941Orientation.signs box19941_15_gram126_run0 0 0 1 11 (44820424855727) false = box19941_15_gram126_left := by decide +kernel

private def box19941_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram126_run0 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram126_right : Option (Grid 12) := box19941_15_gram126_rightRows.map Grid.ofRows
private theorem box19941_15_gram126_right_eq : splitChild? row19941Orientation.signs box19941_15_gram126_run0 0 0 1 11 (44820424855727) true = box19941_15_gram126_right := by decide +kernel

private def box19941_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram126_left.bind (run row19941Orientation.signs 29 0x71535362653253717541324043b774b542b571b4b7a4547154b774b5b47575b4b7a1a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731))).map Grid.toRows)
private def box19941_15_gram127_run0 : Option (Grid 12) := box19941_15_gram127_run0Rows.map Grid.ofRows
private theorem box19941_15_gram127_run0_eq : (box19941_15_gram126_left.bind (run row19941Orientation.signs 29 0x71535362653253717541324043b774b542b571b4b7a4547154b774b5b47575b4b7a1a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731)) = box19941_15_gram127_run0 := by decide +kernel

private theorem box19941_15_gram127_run : box19941_15_gram126_left.bind (run row19941Orientation.signs 29 0x71535362653253717541324043b774b542b571b4b7a4547154b774b5b47575b4b7a1a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731) = box19941_15_gram127_run0 :=
  box19941_15_gram127_run0_eq

def box19941_15_gram127 : Tree 12 := .close 29 0x71535362653253717541324043b774b542b571b4b7a4547154b774b5b47575b4b7a1a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731
private theorem box19941_15_gram127_checked : box19941_15_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram127_run (by decide +kernel)

private def box19941_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_15_gram128_run0 : Option (Grid 12) := box19941_15_gram128_run0Rows.map Grid.ofRows
private theorem box19941_15_gram128_run0_eq : (box19941_15_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731)) = box19941_15_gram128_run0 := by decide +kernel

private theorem box19941_15_gram128_run : box19941_15_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731) = box19941_15_gram128_run0 :=
  box19941_15_gram128_run0_eq

def box19941_15_gram128 : Tree 12 := .close 8 0xba71b74174ba71baa1b4b7a474b1b731
private theorem box19941_15_gram128_checked : box19941_15_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram128_run (by decide +kernel)

def box19941_15_gram126 : Tree 12 := .split 1 0x74ba 1 11 (44820424855727) box19941_15_gram127 box19941_15_gram128
private theorem box19941_15_gram126_checked : box19941_15_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram126_run box19941_15_gram126_left_eq box19941_15_gram126_right_eq box19941_15_gram127_checked box19941_15_gram128_checked

private def box19941_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram125_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1))).map Grid.toRows)
private def box19941_15_gram129_run0 : Option (Grid 12) := box19941_15_gram129_run0Rows.map Grid.ofRows
private theorem box19941_15_gram129_run0_eq : (box19941_15_gram125_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1)) = box19941_15_gram129_run0 := by decide +kernel

private theorem box19941_15_gram129_run : box19941_15_gram125_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1) = box19941_15_gram129_run0 :=
  box19941_15_gram129_run0_eq

private def box19941_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram129_run0 0 0 3 11 (-137347822306155) false).map Grid.toRows)
private def box19941_15_gram129_left : Option (Grid 12) := box19941_15_gram129_leftRows.map Grid.ofRows
private theorem box19941_15_gram129_left_eq : splitChild? row19941Orientation.signs box19941_15_gram129_run0 0 0 3 11 (-137347822306155) false = box19941_15_gram129_left := by decide +kernel

private def box19941_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram129_run0 0 0 3 11 (-137347822306155) true).map Grid.toRows)
private def box19941_15_gram129_right : Option (Grid 12) := box19941_15_gram129_rightRows.map Grid.ofRows
private theorem box19941_15_gram129_right_eq : splitChild? row19941Orientation.signs box19941_15_gram129_run0 0 0 3 11 (-137347822306155) true = box19941_15_gram129_right := by decide +kernel

private def box19941_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram129_left.bind (run row19941Orientation.signs 17 0x81748173814343727452427172517541874074ba71ba43b993b887b3425343b1b731))).map Grid.toRows)
private def box19941_15_gram130_run0 : Option (Grid 12) := box19941_15_gram130_run0Rows.map Grid.ofRows
private theorem box19941_15_gram130_run0_eq : (box19941_15_gram129_left.bind (run row19941Orientation.signs 17 0x81748173814343727452427172517541874074ba71ba43b993b887b3425343b1b731)) = box19941_15_gram130_run0 := by decide +kernel

private theorem box19941_15_gram130_run : box19941_15_gram129_left.bind (run row19941Orientation.signs 17 0x81748173814343727452427172517541874074ba71ba43b993b887b3425343b1b731) = box19941_15_gram130_run0 :=
  box19941_15_gram130_run0_eq

def box19941_15_gram130 : Tree 12 := .close 17 0x81748173814343727452427172517541874074ba71ba43b993b887b3425343b1b731
private theorem box19941_15_gram130_checked : box19941_15_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram130_run (by decide +kernel)

private def box19941_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram129_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3))).map Grid.toRows)
private def box19941_15_gram131_run0 : Option (Grid 12) := box19941_15_gram131_run0Rows.map Grid.ofRows
private theorem box19941_15_gram131_run0_eq : (box19941_15_gram129_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3)) = box19941_15_gram131_run0 := by decide +kernel

private theorem box19941_15_gram131_run : box19941_15_gram129_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3) = box19941_15_gram131_run0 :=
  box19941_15_gram131_run0_eq

private def box19941_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram131_run0 0 0 4 11 (183611521031369) false).map Grid.toRows)
private def box19941_15_gram131_left : Option (Grid 12) := box19941_15_gram131_leftRows.map Grid.ofRows
private theorem box19941_15_gram131_left_eq : splitChild? row19941Orientation.signs box19941_15_gram131_run0 0 0 4 11 (183611521031369) false = box19941_15_gram131_left := by decide +kernel

private def box19941_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram131_run0 0 0 4 11 (183611521031369) true).map Grid.toRows)
private def box19941_15_gram131_right : Option (Grid 12) := box19941_15_gram131_rightRows.map Grid.ofRows
private theorem box19941_15_gram131_right_eq : splitChild? row19941Orientation.signs box19941_15_gram131_run0 0 0 4 11 (183611521031369) true = box19941_15_gram131_right := by decide +kernel

private def box19941_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram131_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_15_gram132_run0 : Option (Grid 12) := box19941_15_gram132_run0Rows.map Grid.ofRows
private theorem box19941_15_gram132_run0_eq : (box19941_15_gram131_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_15_gram132_run0 := by decide +kernel

private theorem box19941_15_gram132_run : box19941_15_gram131_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_15_gram132_run0 :=
  box19941_15_gram132_run0_eq

def box19941_15_gram132 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_15_gram132_checked : box19941_15_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram132_run (by decide +kernel)

private def box19941_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram131_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_15_gram133_run0 : Option (Grid 12) := box19941_15_gram133_run0Rows.map Grid.ofRows
private theorem box19941_15_gram133_run0_eq : (box19941_15_gram131_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_15_gram133_run0 := by decide +kernel

private theorem box19941_15_gram133_run : box19941_15_gram131_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_15_gram133_run0 :=
  box19941_15_gram133_run0_eq

def box19941_15_gram133 : Tree 12 := .close 1 0xb084
private theorem box19941_15_gram133_checked : box19941_15_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram133_run (by decide +kernel)

def box19941_15_gram131 : Tree 12 := .split 4 0x84b0b073708487b3 4 11 (183611521031369) box19941_15_gram132 box19941_15_gram133
private theorem box19941_15_gram131_checked : box19941_15_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram131_run box19941_15_gram131_left_eq box19941_15_gram131_right_eq box19941_15_gram132_checked box19941_15_gram133_checked

def box19941_15_gram129 : Tree 12 := .split 9 0x74ba84b9b051b941b731a1b491b4b1a454b1 3 11 (-137347822306155) box19941_15_gram130 box19941_15_gram131
private theorem box19941_15_gram129_checked : box19941_15_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram129_run box19941_15_gram129_left_eq box19941_15_gram129_right_eq box19941_15_gram130_checked box19941_15_gram131_checked

def box19941_15_gram125 : Tree 12 := .split 0 0x0 4 11 (160479671668762) box19941_15_gram126 box19941_15_gram129
private theorem box19941_15_gram125_checked : box19941_15_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram125_run box19941_15_gram125_left_eq box19941_15_gram125_right_eq box19941_15_gram126_checked box19941_15_gram129_checked

def box19941_15_gram123 : Tree 12 := .split 2 0x54b1b731 3 11 (-160479671668762) box19941_15_gram124 box19941_15_gram125
private theorem box19941_15_gram123_checked : box19941_15_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram123_run box19941_15_gram123_left_eq box19941_15_gram123_right_eq box19941_15_gram124_checked box19941_15_gram125_checked

private def box19941_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram122_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_15_gram134_run0 : Option (Grid 12) := box19941_15_gram134_run0Rows.map Grid.ofRows
private theorem box19941_15_gram134_run0_eq : (box19941_15_gram122_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_15_gram134_run0 := by decide +kernel

private theorem box19941_15_gram134_run : box19941_15_gram122_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_15_gram134_run0 :=
  box19941_15_gram134_run0_eq

private def box19941_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram134_run0 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram134_left : Option (Grid 12) := box19941_15_gram134_leftRows.map Grid.ofRows
private theorem box19941_15_gram134_left_eq : splitChild? row19941Orientation.signs box19941_15_gram134_run0 0 0 4 11 (160479671668762) false = box19941_15_gram134_left := by decide +kernel

private def box19941_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram134_run0 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram134_right : Option (Grid 12) := box19941_15_gram134_rightRows.map Grid.ofRows
private theorem box19941_15_gram134_right_eq : splitChild? row19941Orientation.signs box19941_15_gram134_run0 0 0 4 11 (160479671668762) true = box19941_15_gram134_right := by decide +kernel

private def box19941_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram134_left.bind (run row19941Orientation.signs 17 0xb194917474b1b471b74174ba71bab4a797b4b7a4b174a174b74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_15_gram135_run0 : Option (Grid 12) := box19941_15_gram135_run0Rows.map Grid.ofRows
private theorem box19941_15_gram135_run0_eq : (box19941_15_gram134_left.bind (run row19941Orientation.signs 17 0xb194917474b1b471b74174ba71bab4a797b4b7a4b174a174b74174ba71baa1b4b741)) = box19941_15_gram135_run0 := by decide +kernel

private theorem box19941_15_gram135_run : box19941_15_gram134_left.bind (run row19941Orientation.signs 17 0xb194917474b1b471b74174ba71bab4a797b4b7a4b174a174b74174ba71baa1b4b741) = box19941_15_gram135_run0 :=
  box19941_15_gram135_run0_eq

def box19941_15_gram135 : Tree 12 := .close 17 0xb194917474b1b471b74174ba71bab4a797b4b7a4b174a174b74174ba71baa1b4b741
private theorem box19941_15_gram135_checked : box19941_15_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram135_run (by decide +kernel)

private def box19941_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram134_right.bind (run row19941Orientation.signs 13 0x817487b38173b371874074ba81ba71ba84b9b1a7a1b4b7a4b974))).map Grid.toRows)
private def box19941_15_gram136_run0 : Option (Grid 12) := box19941_15_gram136_run0Rows.map Grid.ofRows
private theorem box19941_15_gram136_run0_eq : (box19941_15_gram134_right.bind (run row19941Orientation.signs 13 0x817487b38173b371874074ba81ba71ba84b9b1a7a1b4b7a4b974)) = box19941_15_gram136_run0 := by decide +kernel

private theorem box19941_15_gram136_run : box19941_15_gram134_right.bind (run row19941Orientation.signs 13 0x817487b38173b371874074ba81ba71ba84b9b1a7a1b4b7a4b974) = box19941_15_gram136_run0 :=
  box19941_15_gram136_run0_eq

def box19941_15_gram136 : Tree 12 := .close 13 0x817487b38173b371874074ba81ba71ba84b9b1a7a1b4b7a4b974
private theorem box19941_15_gram136_checked : box19941_15_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram136_run (by decide +kernel)

def box19941_15_gram134 : Tree 12 := .split 2 0x74bab731 4 11 (160479671668762) box19941_15_gram135 box19941_15_gram136
private theorem box19941_15_gram134_checked : box19941_15_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram134_run box19941_15_gram134_left_eq box19941_15_gram134_right_eq box19941_15_gram135_checked box19941_15_gram136_checked

def box19941_15_gram122 : Tree 12 := .split 0 0x0 1 11 (67952274218334) box19941_15_gram123 box19941_15_gram134
theorem box19941_15_gram122_checked : box19941_15_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram122_run box19941_15_gram122_left_eq box19941_15_gram122_right_eq box19941_15_gram123_checked box19941_15_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

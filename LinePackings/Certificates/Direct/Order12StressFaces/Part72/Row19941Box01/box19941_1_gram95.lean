module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_1_gram95_run : box19941_1_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram1_right

private def box19941_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram1_right 0 0 4 11 (109151191377454) false).map Grid.toRows)
private def box19941_1_gram95_left : Option (Grid 12) := box19941_1_gram95_leftRows.map Grid.ofRows
private theorem box19941_1_gram95_left_eq : splitChild? row19941Orientation.signs box19941_1_gram1_right 0 0 4 11 (109151191377454) false = box19941_1_gram95_left := by decide +kernel

private def box19941_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram1_right 0 0 4 11 (109151191377454) true).map Grid.toRows)
private def box19941_1_gram95_right : Option (Grid 12) := box19941_1_gram95_rightRows.map Grid.ofRows
private theorem box19941_1_gram95_right_eq : splitChild? row19941Orientation.signs box19941_1_gram1_right 0 0 4 11 (109151191377454) true = box19941_1_gram95_right := by decide +kernel

private theorem box19941_1_gram96_run : box19941_1_gram95_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram95_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram95_left

private def box19941_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram95_left 0 0 1 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram96_left : Option (Grid 12) := box19941_1_gram96_leftRows.map Grid.ofRows
private theorem box19941_1_gram96_left_eq : splitChild? row19941Orientation.signs box19941_1_gram95_left 0 0 1 11 (61648127543458) false = box19941_1_gram96_left := by decide +kernel

private def box19941_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram95_left 0 0 1 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram96_right : Option (Grid 12) := box19941_1_gram96_rightRows.map Grid.ofRows
private theorem box19941_1_gram96_right_eq : splitChild? row19941Orientation.signs box19941_1_gram95_left 0 0 1 11 (61648127543458) true = box19941_1_gram96_right := by decide +kernel

private def box19941_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram96_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_1_gram97_run0 : Option (Grid 12) := box19941_1_gram97_run0Rows.map Grid.ofRows
private theorem box19941_1_gram97_run0_eq : (box19941_1_gram96_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_1_gram97_run0 := by decide +kernel

private theorem box19941_1_gram97_run : box19941_1_gram96_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_1_gram97_run0 :=
  box19941_1_gram97_run0_eq

def box19941_1_gram97 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_1_gram97_checked : box19941_1_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram97_run (by decide +kernel)

private def box19941_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram96_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_1_gram98_run0 : Option (Grid 12) := box19941_1_gram98_run0Rows.map Grid.ofRows
private theorem box19941_1_gram98_run0_eq : (box19941_1_gram96_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_1_gram98_run0 := by decide +kernel

private theorem box19941_1_gram98_run : box19941_1_gram96_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_1_gram98_run0 :=
  box19941_1_gram98_run0_eq

private def box19941_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram98_run0 0 0 3 11 (-61648127543458) false).map Grid.toRows)
private def box19941_1_gram98_left : Option (Grid 12) := box19941_1_gram98_leftRows.map Grid.ofRows
private theorem box19941_1_gram98_left_eq : splitChild? row19941Orientation.signs box19941_1_gram98_run0 0 0 3 11 (-61648127543458) false = box19941_1_gram98_left := by decide +kernel

private def box19941_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram98_run0 0 0 3 11 (-61648127543458) true).map Grid.toRows)
private def box19941_1_gram98_right : Option (Grid 12) := box19941_1_gram98_rightRows.map Grid.ofRows
private theorem box19941_1_gram98_right_eq : splitChild? row19941Orientation.signs box19941_1_gram98_run0 0 0 3 11 (-61648127543458) true = box19941_1_gram98_right := by decide +kernel

private def box19941_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram98_left.bind (run row19941Orientation.signs 22 0x615361526532b72163207253605272b150212130321021b5b2532130321021b5b25332102130321021b5b253))).map Grid.toRows)
private def box19941_1_gram99_run0 : Option (Grid 12) := box19941_1_gram99_run0Rows.map Grid.ofRows
private theorem box19941_1_gram99_run0_eq : (box19941_1_gram98_left.bind (run row19941Orientation.signs 22 0x615361526532b72163207253605272b150212130321021b5b2532130321021b5b25332102130321021b5b253)) = box19941_1_gram99_run0 := by decide +kernel

private theorem box19941_1_gram99_run : box19941_1_gram98_left.bind (run row19941Orientation.signs 22 0x615361526532b72163207253605272b150212130321021b5b2532130321021b5b25332102130321021b5b253) = box19941_1_gram99_run0 :=
  box19941_1_gram99_run0_eq

private def box19941_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram99_run0 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram99_left : Option (Grid 12) := box19941_1_gram99_leftRows.map Grid.ofRows
private theorem box19941_1_gram99_left_eq : splitChild? row19941Orientation.signs box19941_1_gram99_run0 0 0 4 11 (61648127543458) false = box19941_1_gram99_left := by decide +kernel

private def box19941_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram99_run0 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram99_right : Option (Grid 12) := box19941_1_gram99_rightRows.map Grid.ofRows
private theorem box19941_1_gram99_right_eq : splitChild? row19941Orientation.signs box19941_1_gram99_run0 0 0 4 11 (61648127543458) true = box19941_1_gram99_right := by decide +kernel

private theorem box19941_1_gram100_run : box19941_1_gram99_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram99_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram99_left

private def box19941_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram99_left 0 0 1 11 (85399659460456) false).map Grid.toRows)
private def box19941_1_gram100_left : Option (Grid 12) := box19941_1_gram100_leftRows.map Grid.ofRows
private theorem box19941_1_gram100_left_eq : splitChild? row19941Orientation.signs box19941_1_gram99_left 0 0 1 11 (85399659460456) false = box19941_1_gram100_left := by decide +kernel

private def box19941_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram99_left 0 0 1 11 (85399659460456) true).map Grid.toRows)
private def box19941_1_gram100_right : Option (Grid 12) := box19941_1_gram100_rightRows.map Grid.ofRows
private theorem box19941_1_gram100_right_eq : splitChild? row19941Orientation.signs box19941_1_gram99_left 0 0 1 11 (85399659460456) true = box19941_1_gram100_right := by decide +kernel

private def box19941_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram100_left.bind (run row19941Orientation.signs 5 0xb2312130321021b5b251))).map Grid.toRows)
private def box19941_1_gram101_run0 : Option (Grid 12) := box19941_1_gram101_run0Rows.map Grid.ofRows
private theorem box19941_1_gram101_run0_eq : (box19941_1_gram100_left.bind (run row19941Orientation.signs 5 0xb2312130321021b5b251)) = box19941_1_gram101_run0 := by decide +kernel

private theorem box19941_1_gram101_run : box19941_1_gram100_left.bind (run row19941Orientation.signs 5 0xb2312130321021b5b251) = box19941_1_gram101_run0 :=
  box19941_1_gram101_run0_eq

def box19941_1_gram101 : Tree 12 := .close 5 0xb2312130321021b5b251
private theorem box19941_1_gram101_checked : box19941_1_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram101_run (by decide +kernel)

private def box19941_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram100_right.bind (run row19941Orientation.signs 32 0x312032baa276a2b3b253725321535362a63265a7a276a37575b4b754a632a27674a5a65375bab754a5b3a5327430a2b3a3414351a2b5a5b4a1b47532703254b172b1))).map Grid.toRows)
private def box19941_1_gram102_run0 : Option (Grid 12) := box19941_1_gram102_run0Rows.map Grid.ofRows
private theorem box19941_1_gram102_run0_eq : (box19941_1_gram100_right.bind (run row19941Orientation.signs 32 0x312032baa276a2b3b253725321535362a63265a7a276a37575b4b754a632a27674a5a65375bab754a5b3a5327430a2b3a3414351a2b5a5b4a1b47532703254b172b1)) = box19941_1_gram102_run0 := by decide +kernel

private def box19941_1_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram102_run0.bind (run row19941Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19941_1_gram102_run32 : Option (Grid 12) := box19941_1_gram102_run32Rows.map Grid.ofRows
private theorem box19941_1_gram102_run32_eq : (box19941_1_gram102_run0.bind (run row19941Orientation.signs 1 0x3120)) = box19941_1_gram102_run32 := by decide +kernel

private theorem box19941_1_gram102_run : box19941_1_gram100_right.bind (run row19941Orientation.signs 33 0x312032baa276a2b3b253725321535362a63265a7a276a37575b4b754a632a27674a5a65375bab754a5b3a5327430a2b3a3414351a2b5a5b4a1b47532703254b172b1) = box19941_1_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x312032baa276a2b3b253725321535362a63265a7a276a37575b4b754a632a27674a5a65375bab754a5b3a5327430a2b3a3414351a2b5a5b4a1b47532703254b172b1 box19941_1_gram102_run0_eq (box19941_1_gram102_run32_eq)

def box19941_1_gram102 : Tree 12 := .close 33 0x312032baa276a2b3b253725321535362a63265a7a276a37575b4b754a632a27674a5a65375bab754a5b3a5327430a2b3a3414351a2b5a5b4a1b47532703254b172b1
private theorem box19941_1_gram102_checked : box19941_1_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram102_run (by decide +kernel)

def box19941_1_gram100 : Tree 12 := .split 0 0x0 1 11 (85399659460456) box19941_1_gram101 box19941_1_gram102
private theorem box19941_1_gram100_checked : box19941_1_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram100_run box19941_1_gram100_left_eq box19941_1_gram100_right_eq box19941_1_gram101_checked box19941_1_gram102_checked

private def box19941_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram99_right.bind (run row19941Orientation.signs 32 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b4715471b74174bab6a7637575b471b4a674b17464b1b671b4715471b74174bab6a775b4a653b471b74174baa3b7b74174bab74174bab74174bab74174baa5b454b1))).map Grid.toRows)
private def box19941_1_gram103_run0 : Option (Grid 12) := box19941_1_gram103_run0Rows.map Grid.ofRows
private theorem box19941_1_gram103_run0_eq : (box19941_1_gram99_right.bind (run row19941Orientation.signs 32 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b4715471b74174bab6a7637575b471b4a674b17464b1b671b4715471b74174bab6a775b4a653b471b74174baa3b7b74174bab74174bab74174bab74174baa5b454b1)) = box19941_1_gram103_run0 := by decide +kernel

private def box19941_1_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram103_run0.bind (run row19941Orientation.signs 14 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b471))).map Grid.toRows)
private def box19941_1_gram103_run32 : Option (Grid 12) := box19941_1_gram103_run32Rows.map Grid.ofRows
private theorem box19941_1_gram103_run32_eq : (box19941_1_gram103_run0.bind (run row19941Orientation.signs 14 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b471)) = box19941_1_gram103_run32 := by decide +kernel

private theorem box19941_1_gram103_run : box19941_1_gram99_right.bind (run row19941Orientation.signs 46 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b4715471b74174bab6a7637575b471b4a674b17464b1b671b4715471b74174bab6a775b4a653b471b74174baa3b7b74174bab74174bab74174bab74174baa5b454b1) = box19941_1_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b4715471b74174bab6a7637575b471b4a674b17464b1b671b4715471b74174bab6a775b4a653b471b74174baa3b7b74174bab74174bab74174bab74174baa5b454b1 box19941_1_gram103_run0_eq (box19941_1_gram103_run32_eq)

def box19941_1_gram103 : Tree 12 := .close 46 0x312032b621b6637575b461b4b17461b2b632653264b154b1b671b4715471b74174bab6a7637575b471b4a674b17464b1b671b4715471b74174bab6a775b4a653b471b74174baa3b7b74174bab74174bab74174bab74174baa5b454b1
private theorem box19941_1_gram103_checked : box19941_1_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram103_run (by decide +kernel)

def box19941_1_gram99 : Tree 12 := .split 22 0x615361526532b72163207253605272b150212130321021b5b2532130321021b5b25332102130321021b5b253 4 11 (61648127543458) box19941_1_gram100 box19941_1_gram103
private theorem box19941_1_gram99_checked : box19941_1_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram99_run box19941_1_gram99_left_eq box19941_1_gram99_right_eq box19941_1_gram100_checked box19941_1_gram103_checked

private def box19941_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram98_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_1_gram104_run0 : Option (Grid 12) := box19941_1_gram104_run0Rows.map Grid.ofRows
private theorem box19941_1_gram104_run0_eq : (box19941_1_gram98_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_1_gram104_run0 := by decide +kernel

private theorem box19941_1_gram104_run : box19941_1_gram98_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_1_gram104_run0 :=
  box19941_1_gram104_run0_eq

def box19941_1_gram104 : Tree 12 := .close 2 0xb352b231
private theorem box19941_1_gram104_checked : box19941_1_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram104_run (by decide +kernel)

def box19941_1_gram98 : Tree 12 := .split 1 0xb251 3 11 (-61648127543458) box19941_1_gram99 box19941_1_gram104
private theorem box19941_1_gram98_checked : box19941_1_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram98_run box19941_1_gram98_left_eq box19941_1_gram98_right_eq box19941_1_gram99_checked box19941_1_gram104_checked

def box19941_1_gram96 : Tree 12 := .split 0 0x0 1 11 (61648127543458) box19941_1_gram97 box19941_1_gram98
private theorem box19941_1_gram96_checked : box19941_1_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram96_run box19941_1_gram96_left_eq box19941_1_gram96_right_eq box19941_1_gram97_checked box19941_1_gram98_checked

private theorem box19941_1_gram105_run : box19941_1_gram95_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram95_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram95_right

private def box19941_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram95_right 0 0 1 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram105_left : Option (Grid 12) := box19941_1_gram105_leftRows.map Grid.ofRows
private theorem box19941_1_gram105_left_eq : splitChild? row19941Orientation.signs box19941_1_gram95_right 0 0 1 11 (61648127543458) false = box19941_1_gram105_left := by decide +kernel

private def box19941_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram95_right 0 0 1 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram105_right : Option (Grid 12) := box19941_1_gram105_rightRows.map Grid.ofRows
private theorem box19941_1_gram105_right_eq : splitChild? row19941Orientation.signs box19941_1_gram95_right 0 0 1 11 (61648127543458) true = box19941_1_gram105_right := by decide +kernel

private def box19941_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram105_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_1_gram106_run0 : Option (Grid 12) := box19941_1_gram106_run0Rows.map Grid.ofRows
private theorem box19941_1_gram106_run0_eq : (box19941_1_gram105_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_1_gram106_run0 := by decide +kernel

private theorem box19941_1_gram106_run : box19941_1_gram105_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_1_gram106_run0 :=
  box19941_1_gram106_run0_eq

def box19941_1_gram106 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_1_gram106_checked : box19941_1_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram106_run (by decide +kernel)

private def box19941_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram105_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_1_gram107_run0 : Option (Grid 12) := box19941_1_gram107_run0Rows.map Grid.ofRows
private theorem box19941_1_gram107_run0_eq : (box19941_1_gram105_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_1_gram107_run0 := by decide +kernel

private theorem box19941_1_gram107_run : box19941_1_gram105_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_1_gram107_run0 :=
  box19941_1_gram107_run0_eq

private def box19941_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram107_run0 0 0 3 11 (-61648127543458) false).map Grid.toRows)
private def box19941_1_gram107_left : Option (Grid 12) := box19941_1_gram107_leftRows.map Grid.ofRows
private theorem box19941_1_gram107_left_eq : splitChild? row19941Orientation.signs box19941_1_gram107_run0 0 0 3 11 (-61648127543458) false = box19941_1_gram107_left := by decide +kernel

private def box19941_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram107_run0 0 0 3 11 (-61648127543458) true).map Grid.toRows)
private def box19941_1_gram107_right : Option (Grid 12) := box19941_1_gram107_rightRows.map Grid.ofRows
private theorem box19941_1_gram107_right_eq : splitChild? row19941Orientation.signs box19941_1_gram107_run0 0 0 3 11 (-61648127543458) true = box19941_1_gram107_right := by decide +kernel

private def box19941_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram107_left.bind (run row19941Orientation.signs 5 0x74bab74174bab721b253))).map Grid.toRows)
private def box19941_1_gram108_run0 : Option (Grid 12) := box19941_1_gram108_run0Rows.map Grid.ofRows
private theorem box19941_1_gram108_run0_eq : (box19941_1_gram107_left.bind (run row19941Orientation.signs 5 0x74bab74174bab721b253)) = box19941_1_gram108_run0 := by decide +kernel

private theorem box19941_1_gram108_run : box19941_1_gram107_left.bind (run row19941Orientation.signs 5 0x74bab74174bab721b253) = box19941_1_gram108_run0 :=
  box19941_1_gram108_run0_eq

private def box19941_1_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram108_run0 0 0 4 11 (159316023389000) false).map Grid.toRows)
private def box19941_1_gram108_left : Option (Grid 12) := box19941_1_gram108_leftRows.map Grid.ofRows
private theorem box19941_1_gram108_left_eq : splitChild? row19941Orientation.signs box19941_1_gram108_run0 0 0 4 11 (159316023389000) false = box19941_1_gram108_left := by decide +kernel

private def box19941_1_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram108_run0 0 0 4 11 (159316023389000) true).map Grid.toRows)
private def box19941_1_gram108_right : Option (Grid 12) := box19941_1_gram108_rightRows.map Grid.ofRows
private theorem box19941_1_gram108_right_eq : splitChild? row19941Orientation.signs box19941_1_gram108_run0 0 0 4 11 (159316023389000) true = box19941_1_gram108_right := by decide +kernel

private def box19941_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram108_left.bind (run row19941Orientation.signs 8 0xb471b74174ba71bab1a7a1b4b471b741))).map Grid.toRows)
private def box19941_1_gram109_run0 : Option (Grid 12) := box19941_1_gram109_run0Rows.map Grid.ofRows
private theorem box19941_1_gram109_run0_eq : (box19941_1_gram108_left.bind (run row19941Orientation.signs 8 0xb471b74174ba71bab1a7a1b4b471b741)) = box19941_1_gram109_run0 := by decide +kernel

private theorem box19941_1_gram109_run : box19941_1_gram108_left.bind (run row19941Orientation.signs 8 0xb471b74174ba71bab1a7a1b4b471b741) = box19941_1_gram109_run0 :=
  box19941_1_gram109_run0_eq

def box19941_1_gram109 : Tree 12 := .close 8 0xb471b74174ba71bab1a7a1b4b471b741
private theorem box19941_1_gram109_checked : box19941_1_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram109_run (by decide +kernel)

private def box19941_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram108_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a4b741))).map Grid.toRows)
private def box19941_1_gram110_run0 : Option (Grid 12) := box19941_1_gram110_run0Rows.map Grid.ofRows
private theorem box19941_1_gram110_run0_eq : (box19941_1_gram108_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a4b741)) = box19941_1_gram110_run0 := by decide +kernel

private theorem box19941_1_gram110_run : box19941_1_gram108_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a4b741) = box19941_1_gram110_run0 :=
  box19941_1_gram110_run0_eq

def box19941_1_gram110 : Tree 12 := .close 4 0x71baa1b4b7a4b741
private theorem box19941_1_gram110_checked : box19941_1_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram110_run (by decide +kernel)

def box19941_1_gram108 : Tree 12 := .split 5 0x74bab74174bab721b253 4 11 (159316023389000) box19941_1_gram109 box19941_1_gram110
private theorem box19941_1_gram108_checked : box19941_1_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram107_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram108_run box19941_1_gram108_left_eq box19941_1_gram108_right_eq box19941_1_gram109_checked box19941_1_gram110_checked

private def box19941_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram107_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_1_gram111_run0 : Option (Grid 12) := box19941_1_gram111_run0Rows.map Grid.ofRows
private theorem box19941_1_gram111_run0_eq : (box19941_1_gram107_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_1_gram111_run0 := by decide +kernel

private theorem box19941_1_gram111_run : box19941_1_gram107_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_1_gram111_run0 :=
  box19941_1_gram111_run0_eq

def box19941_1_gram111 : Tree 12 := .close 2 0xb352b231
private theorem box19941_1_gram111_checked : box19941_1_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram111_run (by decide +kernel)

def box19941_1_gram107 : Tree 12 := .split 1 0xb251 3 11 (-61648127543458) box19941_1_gram108 box19941_1_gram111
private theorem box19941_1_gram107_checked : box19941_1_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram107_run box19941_1_gram107_left_eq box19941_1_gram107_right_eq box19941_1_gram108_checked box19941_1_gram111_checked

def box19941_1_gram105 : Tree 12 := .split 0 0x0 1 11 (61648127543458) box19941_1_gram106 box19941_1_gram107
private theorem box19941_1_gram105_checked : box19941_1_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram105_run box19941_1_gram105_left_eq box19941_1_gram105_right_eq box19941_1_gram106_checked box19941_1_gram107_checked

def box19941_1_gram95 : Tree 12 := .split 0 0x0 4 11 (109151191377454) box19941_1_gram96 box19941_1_gram105
theorem box19941_1_gram95_checked : box19941_1_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram95_run box19941_1_gram95_left_eq box19941_1_gram95_right_eq box19941_1_gram96_checked box19941_1_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

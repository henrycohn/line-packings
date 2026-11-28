module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram239_run : box19941_18_gram205_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram205_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram205_right

private def box19941_18_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram205_right 0 0 1 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram239_left : Option (Grid 12) := box19941_18_gram239_leftRows.map Grid.ofRows
private theorem box19941_18_gram239_left_eq : splitChild? row19941Orientation.signs box19941_18_gram205_right 0 0 1 11 (92309950884086) false = box19941_18_gram239_left := by decide +kernel

private def box19941_18_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram205_right 0 0 1 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram239_right : Option (Grid 12) := box19941_18_gram239_rightRows.map Grid.ofRows
private theorem box19941_18_gram239_right_eq : splitChild? row19941Orientation.signs box19941_18_gram205_right 0 0 1 11 (92309950884086) true = box19941_18_gram239_right := by decide +kernel

private def box19941_18_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram239_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_18_gram240_run0 : Option (Grid 12) := box19941_18_gram240_run0Rows.map Grid.ofRows
private theorem box19941_18_gram240_run0_eq : (box19941_18_gram239_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_18_gram240_run0 := by decide +kernel

private theorem box19941_18_gram240_run : box19941_18_gram239_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_18_gram240_run0 :=
  box19941_18_gram240_run0_eq

private def box19941_18_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram240_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram240_left : Option (Grid 12) := box19941_18_gram240_leftRows.map Grid.ofRows
private theorem box19941_18_gram240_left_eq : splitChild? row19941Orientation.signs box19941_18_gram240_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram240_left := by decide +kernel

private def box19941_18_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram240_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram240_right : Option (Grid 12) := box19941_18_gram240_rightRows.map Grid.ofRows
private theorem box19941_18_gram240_right_eq : splitChild? row19941Orientation.signs box19941_18_gram240_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram240_right := by decide +kernel

private def box19941_18_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram240_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_18_gram241_run0 : Option (Grid 12) := box19941_18_gram241_run0Rows.map Grid.ofRows
private theorem box19941_18_gram241_run0_eq : (box19941_18_gram240_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_18_gram241_run0 := by decide +kernel

private theorem box19941_18_gram241_run : box19941_18_gram240_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_18_gram241_run0 :=
  box19941_18_gram241_run0_eq

private def box19941_18_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram241_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram241_left : Option (Grid 12) := box19941_18_gram241_leftRows.map Grid.ofRows
private theorem box19941_18_gram241_left_eq : splitChild? row19941Orientation.signs box19941_18_gram241_run0 0 0 4 11 (92309950884086) false = box19941_18_gram241_left := by decide +kernel

private def box19941_18_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram241_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram241_right : Option (Grid 12) := box19941_18_gram241_rightRows.map Grid.ofRows
private theorem box19941_18_gram241_right_eq : splitChild? row19941Orientation.signs box19941_18_gram241_run0 0 0 4 11 (92309950884086) true = box19941_18_gram241_right := by decide +kernel

private def box19941_18_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram241_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1))).map Grid.toRows)
private def box19941_18_gram242_run0 : Option (Grid 12) := box19941_18_gram242_run0Rows.map Grid.ofRows
private theorem box19941_18_gram242_run0_eq : (box19941_18_gram241_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1)) = box19941_18_gram242_run0 := by decide +kernel

private theorem box19941_18_gram242_run : box19941_18_gram241_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1) = box19941_18_gram242_run0 :=
  box19941_18_gram242_run0_eq

private def box19941_18_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram242_run0 0 0 1 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram242_left : Option (Grid 12) := box19941_18_gram242_leftRows.map Grid.ofRows
private theorem box19941_18_gram242_left_eq : splitChild? row19941Orientation.signs box19941_18_gram242_run0 0 0 1 11 (80811193547057) false = box19941_18_gram242_left := by decide +kernel

private def box19941_18_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram242_run0 0 0 1 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram242_right : Option (Grid 12) := box19941_18_gram242_rightRows.map Grid.ofRows
private theorem box19941_18_gram242_right_eq : splitChild? row19941Orientation.signs box19941_18_gram242_run0 0 0 1 11 (80811193547057) true = box19941_18_gram242_right := by decide +kernel

private def box19941_18_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram242_left.bind (run row19941Orientation.signs 17 0xb1a7b7a474b1b7a1b74174ba71bab74174bab75475ba74baa5b4a1b4b75474b154b1))).map Grid.toRows)
private def box19941_18_gram243_run0 : Option (Grid 12) := box19941_18_gram243_run0Rows.map Grid.ofRows
private theorem box19941_18_gram243_run0_eq : (box19941_18_gram242_left.bind (run row19941Orientation.signs 17 0xb1a7b7a474b1b7a1b74174ba71bab74174bab75475ba74baa5b4a1b4b75474b154b1)) = box19941_18_gram243_run0 := by decide +kernel

private theorem box19941_18_gram243_run : box19941_18_gram242_left.bind (run row19941Orientation.signs 17 0xb1a7b7a474b1b7a1b74174ba71bab74174bab75475ba74baa5b4a1b4b75474b154b1) = box19941_18_gram243_run0 :=
  box19941_18_gram243_run0_eq

def box19941_18_gram243 : Tree 12 := .close 17 0xb1a7b7a474b1b7a1b74174ba71bab74174bab75475ba74baa5b4a1b4b75474b154b1
private theorem box19941_18_gram243_checked : box19941_18_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram242_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram243_run (by decide +kernel)

private def box19941_18_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram242_right.bind (run row19941Orientation.signs 32 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074bab6a7a6746052653264b150b140b1b7a1b671b741637074ba617575b4b073b741703174ba71ba70b4b754a5b174b1657175ba74ba71baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_18_gram244_run0 : Option (Grid 12) := box19941_18_gram244_run0Rows.map Grid.ofRows
private theorem box19941_18_gram244_run0_eq : (box19941_18_gram242_right.bind (run row19941Orientation.signs 32 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074bab6a7a6746052653264b150b140b1b7a1b671b741637074ba617575b4b073b741703174ba71ba70b4b754a5b174b1657175ba74ba71baa5b4a1b454b1b051b731)) = box19941_18_gram244_run0 := by decide +kernel

private def box19941_18_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram244_run0.bind (run row19941Orientation.signs 21 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074ba))).map Grid.toRows)
private def box19941_18_gram244_run32 : Option (Grid 12) := box19941_18_gram244_run32Rows.map Grid.ofRows
private theorem box19941_18_gram244_run32_eq : (box19941_18_gram244_run0.bind (run row19941Orientation.signs 21 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074ba)) = box19941_18_gram244_run32 := by decide +kernel

private theorem box19941_18_gram244_run : box19941_18_gram242_right.bind (run row19941Orientation.signs 53 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074bab6a7a6746052653264b150b140b1b7a1b671b741637074ba617575b4b073b741703174ba71ba70b4b754a5b174b1657175ba74ba71baa5b4a1b454b1b051b731) = box19941_18_gram244_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074bab6a7a6746052653264b150b140b1b7a1b671b741637074ba617575b4b073b741703174ba71ba70b4b754a5b174b1657175ba74ba71baa5b4a1b454b1b051b731 box19941_18_gram244_run0_eq (box19941_18_gram244_run32_eq)

def box19941_18_gram244 : Tree 12 := .close 53 0xb376b6a563a565a3a563b653a6536532b74163b0637074baa3b7b6a760b4a67464b1b671b741612074bab6a7a6746052653264b150b140b1b7a1b671b741637074ba617575b4b073b741703174ba71ba70b4b754a5b174b1657175ba74ba71baa5b4a1b454b1b051b731
private theorem box19941_18_gram244_checked : box19941_18_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram244_run (by decide +kernel)

def box19941_18_gram242 : Tree 12 := .split 3 0x75baa5b454b1 1 11 (80811193547057) box19941_18_gram243 box19941_18_gram244
private theorem box19941_18_gram242_checked : box19941_18_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram242_run box19941_18_gram242_left_eq box19941_18_gram242_right_eq box19941_18_gram243_checked box19941_18_gram244_checked

private def box19941_18_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram241_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_18_gram245_run0 : Option (Grid 12) := box19941_18_gram245_run0Rows.map Grid.ofRows
private theorem box19941_18_gram245_run0_eq : (box19941_18_gram241_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4)) = box19941_18_gram245_run0 := by decide +kernel

private theorem box19941_18_gram245_run : box19941_18_gram241_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4) = box19941_18_gram245_run0 :=
  box19941_18_gram245_run0_eq

def box19941_18_gram245 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174baa1b4
private theorem box19941_18_gram245_checked : box19941_18_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram245_run (by decide +kernel)

def box19941_18_gram241 : Tree 12 := .split 2 0x74bab731 4 11 (92309950884086) box19941_18_gram242 box19941_18_gram245
private theorem box19941_18_gram241_checked : box19941_18_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram241_run box19941_18_gram241_left_eq box19941_18_gram241_right_eq box19941_18_gram242_checked box19941_18_gram245_checked

private def box19941_18_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram240_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_18_gram246_run0 : Option (Grid 12) := box19941_18_gram246_run0Rows.map Grid.ofRows
private theorem box19941_18_gram246_run0_eq : (box19941_18_gram240_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_18_gram246_run0 := by decide +kernel

private theorem box19941_18_gram246_run : box19941_18_gram240_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_18_gram246_run0 :=
  box19941_18_gram246_run0_eq

def box19941_18_gram246 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_18_gram246_checked : box19941_18_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram246_run (by decide +kernel)

def box19941_18_gram240 : Tree 12 := .split 1 0xb251 3 11 (-92309950884087) box19941_18_gram241 box19941_18_gram246
private theorem box19941_18_gram240_checked : box19941_18_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram240_run box19941_18_gram240_left_eq box19941_18_gram240_right_eq box19941_18_gram241_checked box19941_18_gram246_checked

private def box19941_18_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram239_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051))).map Grid.toRows)
private def box19941_18_gram247_run0 : Option (Grid 12) := box19941_18_gram247_run0Rows.map Grid.ofRows
private theorem box19941_18_gram247_run0_eq : (box19941_18_gram239_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051)) = box19941_18_gram247_run0 := by decide +kernel

private theorem box19941_18_gram247_run : box19941_18_gram239_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051) = box19941_18_gram247_run0 :=
  box19941_18_gram247_run0_eq

private def box19941_18_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram247_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram247_left : Option (Grid 12) := box19941_18_gram247_leftRows.map Grid.ofRows
private theorem box19941_18_gram247_left_eq : splitChild? row19941Orientation.signs box19941_18_gram247_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram247_left := by decide +kernel

private def box19941_18_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram247_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram247_right : Option (Grid 12) := box19941_18_gram247_rightRows.map Grid.ofRows
private theorem box19941_18_gram247_right_eq : splitChild? row19941Orientation.signs box19941_18_gram247_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram247_right := by decide +kernel

private def box19941_18_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram247_left.bind (run row19941Orientation.signs 6 0xb0736571708174ba81b3b731))).map Grid.toRows)
private def box19941_18_gram248_run0 : Option (Grid 12) := box19941_18_gram248_run0Rows.map Grid.ofRows
private theorem box19941_18_gram248_run0_eq : (box19941_18_gram247_left.bind (run row19941Orientation.signs 6 0xb0736571708174ba81b3b731)) = box19941_18_gram248_run0 := by decide +kernel

private theorem box19941_18_gram248_run : box19941_18_gram247_left.bind (run row19941Orientation.signs 6 0xb0736571708174ba81b3b731) = box19941_18_gram248_run0 :=
  box19941_18_gram248_run0_eq

private def box19941_18_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram248_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram248_left : Option (Grid 12) := box19941_18_gram248_leftRows.map Grid.ofRows
private theorem box19941_18_gram248_left_eq : splitChild? row19941Orientation.signs box19941_18_gram248_run0 0 0 4 11 (92309950884086) false = box19941_18_gram248_left := by decide +kernel

private def box19941_18_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram248_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram248_right : Option (Grid 12) := box19941_18_gram248_rightRows.map Grid.ofRows
private theorem box19941_18_gram248_right_eq : splitChild? row19941Orientation.signs box19941_18_gram248_run0 0 0 4 11 (92309950884086) true = box19941_18_gram248_right := by decide +kernel

private def box19941_18_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram248_left.bind (run row19941Orientation.signs 12 0x74bab754653265716320612075b4605250b1b07370b454b1))).map Grid.toRows)
private def box19941_18_gram249_run0 : Option (Grid 12) := box19941_18_gram249_run0Rows.map Grid.ofRows
private theorem box19941_18_gram249_run0_eq : (box19941_18_gram248_left.bind (run row19941Orientation.signs 12 0x74bab754653265716320612075b4605250b1b07370b454b1)) = box19941_18_gram249_run0 := by decide +kernel

private theorem box19941_18_gram249_run : box19941_18_gram248_left.bind (run row19941Orientation.signs 12 0x74bab754653265716320612075b4605250b1b07370b454b1) = box19941_18_gram249_run0 :=
  box19941_18_gram249_run0_eq

private def box19941_18_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram249_run0 0 0 1 11 (103808708221115) false).map Grid.toRows)
private def box19941_18_gram249_left : Option (Grid 12) := box19941_18_gram249_leftRows.map Grid.ofRows
private theorem box19941_18_gram249_left_eq : splitChild? row19941Orientation.signs box19941_18_gram249_run0 0 0 1 11 (103808708221115) false = box19941_18_gram249_left := by decide +kernel

private def box19941_18_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram249_run0 0 0 1 11 (103808708221115) true).map Grid.toRows)
private def box19941_18_gram249_right : Option (Grid 12) := box19941_18_gram249_rightRows.map Grid.ofRows
private theorem box19941_18_gram249_right_eq : splitChild? row19941Orientation.signs box19941_18_gram249_run0 0 0 1 11 (103808708221115) true = box19941_18_gram249_right := by decide +kernel

private def box19941_18_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram249_left.bind (run row19941Orientation.signs 32 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532b671b74164b0612074bab6a7637597b475b491a4a974a674653264b1b671b74174bab74174bab741632074baa5b4a1b4b253605254b150b140b1b251b051b741))).map Grid.toRows)
private def box19941_18_gram250_run0 : Option (Grid 12) := box19941_18_gram250_run0Rows.map Grid.ofRows
private theorem box19941_18_gram250_run0_eq : (box19941_18_gram249_left.bind (run row19941Orientation.signs 32 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532b671b74164b0612074bab6a7637597b475b491a4a974a674653264b1b671b74174bab74174bab741632074baa5b4a1b4b253605254b150b140b1b251b051b741)) = box19941_18_gram250_run0 := by decide +kernel

private def box19941_18_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram250_run0.bind (run row19941Orientation.signs 27 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532))).map Grid.toRows)
private def box19941_18_gram250_run32 : Option (Grid 12) := box19941_18_gram250_run32Rows.map Grid.ofRows
private theorem box19941_18_gram250_run32_eq : (box19941_18_gram250_run0.bind (run row19941Orientation.signs 27 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532)) = box19941_18_gram250_run32 := by decide +kernel

private theorem box19941_18_gram250_run : box19941_18_gram249_left.bind (run row19941Orientation.signs 59 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532b671b74164b0612074bab6a7637597b475b491a4a974a674653264b1b671b74174bab74174bab741632074baa5b4a1b4b253605254b150b140b1b251b051b741) = box19941_18_gram250_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532b671b74164b0612074bab6a7637597b475b491a4a974a674653264b1b671b74174bab74174bab741632074baa5b4a1b4b253605254b150b140b1b251b051b741 box19941_18_gram250_run0_eq (box19941_18_gram250_run32_eq)

def box19941_18_gram250 : Tree 12 := .close 59 0xa19661b5a675a16561b4a9749174a5636152b632653264b1976163b0b63074baa3b7b6a7637575b461b460b4a67491746152b6326532b671b74164b0612074bab6a7637597b475b491a4a974a674653264b1b671b74174bab74174bab741632074baa5b4a1b4b253605254b150b140b1b251b051b741
private theorem box19941_18_gram250_checked : box19941_18_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram249_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram250_run (by decide +kernel)

private def box19941_18_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram249_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561b4a563b653a653653264b063b060b4b073b632b671b34143bab6a7a3756375a653b2536152653263756532b341637575b4a3546532a5b14351632074ba71baa1b4605254b150b1b051b731))).map Grid.toRows)
private def box19941_18_gram251_run0 : Option (Grid 12) := box19941_18_gram251_run0Rows.map Grid.ofRows
private theorem box19941_18_gram251_run0_eq : (box19941_18_gram249_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561b4a563b653a653653264b063b060b4b073b632b671b34143bab6a7a3756375a653b2536152653263756532b341637575b4a3546532a5b14351632074ba71baa1b4605254b150b1b051b731)) = box19941_18_gram251_run0 := by decide +kernel

private def box19941_18_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram251_run0.bind (run row19941Orientation.signs 10 0xb1a6a1b561b5a67561b4a563b653a653653264b0))).map Grid.toRows)
private def box19941_18_gram251_run32 : Option (Grid 12) := box19941_18_gram251_run32Rows.map Grid.ofRows
private theorem box19941_18_gram251_run32_eq : (box19941_18_gram251_run0.bind (run row19941Orientation.signs 10 0xb1a6a1b561b5a67561b4a563b653a653653264b0)) = box19941_18_gram251_run32 := by decide +kernel

private theorem box19941_18_gram251_run : box19941_18_gram249_right.bind (run row19941Orientation.signs 42 0xb1a6a1b561b5a67561b4a563b653a653653264b063b060b4b073b632b671b34143bab6a7a3756375a653b2536152653263756532b341637575b4a3546532a5b14351632074ba71baa1b4605254b150b1b051b731) = box19941_18_gram251_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb1a6a1b561b5a67561b4a563b653a653653264b063b060b4b073b632b671b34143bab6a7a3756375a653b2536152653263756532b341637575b4a3546532a5b14351632074ba71baa1b4605254b150b1b051b731 box19941_18_gram251_run0_eq (box19941_18_gram251_run32_eq)

def box19941_18_gram251 : Tree 12 := .close 42 0xb1a6a1b561b5a67561b4a563b653a653653264b063b060b4b073b632b671b34143bab6a7a3756375a653b2536152653263756532b341637575b4a3546532a5b14351632074ba71baa1b4605254b150b1b051b731
private theorem box19941_18_gram251_checked : box19941_18_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram251_run (by decide +kernel)

def box19941_18_gram249 : Tree 12 := .split 12 0x74bab754653265716320612075b4605250b1b07370b454b1 1 11 (103808708221115) box19941_18_gram250 box19941_18_gram251
private theorem box19941_18_gram249_checked : box19941_18_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram249_run box19941_18_gram249_left_eq box19941_18_gram249_right_eq box19941_18_gram250_checked box19941_18_gram251_checked

private def box19941_18_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram248_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b7419041612074ba61b963b8b6a764a761b4b974a6749174605264b150b1b671b74174bab6a7617597b475b491a4a974a674b07364b1b671b74174ba71baa1b470b454b1b741))).map Grid.toRows)
private def box19941_18_gram252_run0 : Option (Grid 12) := box19941_18_gram252_run0Rows.map Grid.ofRows
private theorem box19941_18_gram252_run0_eq : (box19941_18_gram248_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b7419041612074ba61b963b8b6a764a761b4b974a6749174605264b150b1b671b74174bab6a7617597b475b491a4a974a674b07364b1b671b74174ba71baa1b470b454b1b741)) = box19941_18_gram252_run0 := by decide +kernel

private def box19941_18_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram252_run0.bind (run row19941Orientation.signs 22 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b74190416120))).map Grid.toRows)
private def box19941_18_gram252_run32 : Option (Grid 12) := box19941_18_gram252_run32Rows.map Grid.ofRows
private theorem box19941_18_gram252_run32_eq : (box19941_18_gram252_run0.bind (run row19941Orientation.signs 22 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b74190416120)) = box19941_18_gram252_run32 := by decide +kernel

private theorem box19941_18_gram252_run : box19941_18_gram248_right.bind (run row19941Orientation.signs 54 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b7419041612074ba61b963b8b6a764a761b4b974a6749174605264b150b1b671b74174bab6a7617597b475b491a4a974a674b07364b1b671b74174ba71baa1b470b454b1b741) = box19941_18_gram252_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b7419041612074ba61b963b8b6a764a761b4b974a6749174605264b150b1b671b74174bab6a7617597b475b491a4a974a674b07364b1b671b74174ba71baa1b470b454b1b741 box19941_18_gram252_run0_eq (box19941_18_gram252_run32_eq)

def box19941_18_gram252 : Tree 12 := .close 54 0x926121306120321061b960b9219661b4b974b6749174907490626152653264b192b190819761b7419041612074ba61b963b8b6a764a761b4b974a6749174605264b150b1b671b74174bab6a7617597b475b491a4a974a674b07364b1b671b74174ba71baa1b470b454b1b741
private theorem box19941_18_gram252_checked : box19941_18_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram252_run (by decide +kernel)

def box19941_18_gram248 : Tree 12 := .split 6 0xb0736571708174ba81b3b731 4 11 (92309950884086) box19941_18_gram249 box19941_18_gram252
private theorem box19941_18_gram248_checked : box19941_18_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram247_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram248_run box19941_18_gram248_left_eq box19941_18_gram248_right_eq box19941_18_gram249_checked box19941_18_gram252_checked

private def box19941_18_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram247_right.bind (run row19941Orientation.signs 32 0x63a5a3756375a365a5b3a6535362753265327531a32121306320321021b5b2535362605250212130321021b572b3b25353626532a2b1213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_18_gram253_run0 : Option (Grid 12) := box19941_18_gram253_run0Rows.map Grid.ofRows
private theorem box19941_18_gram253_run0_eq : (box19941_18_gram247_right.bind (run row19941Orientation.signs 32 0x63a5a3756375a365a5b3a6535362753265327531a32121306320321021b5b2535362605250212130321021b572b3b25353626532a2b1213063203210a2b521b5b253)) = box19941_18_gram253_run0 := by decide +kernel

private def box19941_18_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram253_run0.bind (run row19941Orientation.signs 1 0x63a5))).map Grid.toRows)
private def box19941_18_gram253_run32 : Option (Grid 12) := box19941_18_gram253_run32Rows.map Grid.ofRows
private theorem box19941_18_gram253_run32_eq : (box19941_18_gram253_run0.bind (run row19941Orientation.signs 1 0x63a5)) = box19941_18_gram253_run32 := by decide +kernel

private theorem box19941_18_gram253_run : box19941_18_gram247_right.bind (run row19941Orientation.signs 33 0x63a5a3756375a365a5b3a6535362753265327531a32121306320321021b5b2535362605250212130321021b572b3b25353626532a2b1213063203210a2b521b5b253) = box19941_18_gram253_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x63a5a3756375a365a5b3a6535362753265327531a32121306320321021b5b2535362605250212130321021b572b3b25353626532a2b1213063203210a2b521b5b253 box19941_18_gram253_run0_eq (box19941_18_gram253_run32_eq)

def box19941_18_gram253 : Tree 12 := .close 33 0x63a5a3756375a365a5b3a6535362753265327531a32121306320321021b5b2535362605250212130321021b572b3b25353626532a2b1213063203210a2b521b5b253
private theorem box19941_18_gram253_checked : box19941_18_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram253_run (by decide +kernel)

def box19941_18_gram247 : Tree 12 := .split 4 0xa5b1a1b4b251b051 3 11 (-92309950884087) box19941_18_gram248 box19941_18_gram253
private theorem box19941_18_gram247_checked : box19941_18_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram239_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram247_run box19941_18_gram247_left_eq box19941_18_gram247_right_eq box19941_18_gram248_checked box19941_18_gram253_checked

def box19941_18_gram239 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram240 box19941_18_gram247
theorem box19941_18_gram239_checked : box19941_18_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram205_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram239_run box19941_18_gram239_left_eq box19941_18_gram239_right_eq box19941_18_gram240_checked box19941_18_gram247_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

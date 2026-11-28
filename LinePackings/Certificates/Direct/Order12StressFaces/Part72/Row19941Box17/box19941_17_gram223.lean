module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram223_run : box19941_17_gram191_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram191_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram191_right

private def box19941_17_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram191_right 0 0 1 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram223_left : Option (Grid 12) := box19941_17_gram223_leftRows.map Grid.ofRows
private theorem box19941_17_gram223_left_eq : splitChild? row19941Orientation.signs box19941_17_gram191_right 0 0 1 11 (91901038730146) false = box19941_17_gram223_left := by decide +kernel

private def box19941_17_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram191_right 0 0 1 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram223_right : Option (Grid 12) := box19941_17_gram223_rightRows.map Grid.ofRows
private theorem box19941_17_gram223_right_eq : splitChild? row19941Orientation.signs box19941_17_gram191_right 0 0 1 11 (91901038730146) true = box19941_17_gram223_right := by decide +kernel

private def box19941_17_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram223_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_17_gram224_run0 : Option (Grid 12) := box19941_17_gram224_run0Rows.map Grid.ofRows
private theorem box19941_17_gram224_run0_eq : (box19941_17_gram223_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_17_gram224_run0 := by decide +kernel

private theorem box19941_17_gram224_run : box19941_17_gram223_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_17_gram224_run0 :=
  box19941_17_gram224_run0_eq

private def box19941_17_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram224_run0 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram224_left : Option (Grid 12) := box19941_17_gram224_leftRows.map Grid.ofRows
private theorem box19941_17_gram224_left_eq : splitChild? row19941Orientation.signs box19941_17_gram224_run0 0 0 4 11 (91901038730146) false = box19941_17_gram224_left := by decide +kernel

private def box19941_17_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram224_run0 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram224_right : Option (Grid 12) := box19941_17_gram224_rightRows.map Grid.ofRows
private theorem box19941_17_gram224_right_eq : splitChild? row19941Orientation.signs box19941_17_gram224_run0 0 0 4 11 (91901038730146) true = box19941_17_gram224_right := by decide +kernel

private def box19941_17_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram224_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_17_gram225_run0 : Option (Grid 12) := box19941_17_gram225_run0Rows.map Grid.ofRows
private theorem box19941_17_gram225_run0_eq : (box19941_17_gram224_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_17_gram225_run0 := by decide +kernel

private theorem box19941_17_gram225_run : box19941_17_gram224_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_17_gram225_run0 :=
  box19941_17_gram225_run0_eq

private def box19941_17_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram225_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram225_left : Option (Grid 12) := box19941_17_gram225_leftRows.map Grid.ofRows
private theorem box19941_17_gram225_left_eq : splitChild? row19941Orientation.signs box19941_17_gram225_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram225_left := by decide +kernel

private def box19941_17_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram225_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram225_right : Option (Grid 12) := box19941_17_gram225_rightRows.map Grid.ofRows
private theorem box19941_17_gram225_right_eq : splitChild? row19941Orientation.signs box19941_17_gram225_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram225_right := by decide +kernel

private def box19941_17_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram225_left.bind (run row19941Orientation.signs 3 0x75ba74bab731))).map Grid.toRows)
private def box19941_17_gram226_run0 : Option (Grid 12) := box19941_17_gram226_run0Rows.map Grid.ofRows
private theorem box19941_17_gram226_run0_eq : (box19941_17_gram225_left.bind (run row19941Orientation.signs 3 0x75ba74bab731)) = box19941_17_gram226_run0 := by decide +kernel

private theorem box19941_17_gram226_run : box19941_17_gram225_left.bind (run row19941Orientation.signs 3 0x75ba74bab731) = box19941_17_gram226_run0 :=
  box19941_17_gram226_run0_eq

private def box19941_17_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram226_run0 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram226_left : Option (Grid 12) := box19941_17_gram226_leftRows.map Grid.ofRows
private theorem box19941_17_gram226_left_eq : splitChild? row19941Orientation.signs box19941_17_gram226_run0 0 0 1 11 (80379861973070) false = box19941_17_gram226_left := by decide +kernel

private def box19941_17_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram226_run0 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram226_right : Option (Grid 12) := box19941_17_gram226_rightRows.map Grid.ofRows
private theorem box19941_17_gram226_right_eq : splitChild? row19941Orientation.signs box19941_17_gram226_run0 0 0 1 11 (80379861973070) true = box19941_17_gram226_right := by decide +kernel

private def box19941_17_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram226_left.bind (run row19941Orientation.signs 15 0xb1a7b7a474b1b7a1b74174ba71bab75475ba74baa1b4b754a5b174b154b1))).map Grid.toRows)
private def box19941_17_gram227_run0 : Option (Grid 12) := box19941_17_gram227_run0Rows.map Grid.ofRows
private theorem box19941_17_gram227_run0_eq : (box19941_17_gram226_left.bind (run row19941Orientation.signs 15 0xb1a7b7a474b1b7a1b74174ba71bab75475ba74baa1b4b754a5b174b154b1)) = box19941_17_gram227_run0 := by decide +kernel

private theorem box19941_17_gram227_run : box19941_17_gram226_left.bind (run row19941Orientation.signs 15 0xb1a7b7a474b1b7a1b74174ba71bab75475ba74baa1b4b754a5b174b154b1) = box19941_17_gram227_run0 :=
  box19941_17_gram227_run0_eq

def box19941_17_gram227 : Tree 12 := .close 15 0xb1a7b7a474b1b7a1b74174ba71bab75475ba74baa1b4b754a5b174b154b1
private theorem box19941_17_gram227_checked : box19941_17_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram226_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram227_run (by decide +kernel)

private def box19941_17_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram226_right.bind (run row19941Orientation.signs 32 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b074bab6a76175a6746052653274b164b150b1b671b7417541637074bab07375b1b7a1b741703175ba74ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731))).map Grid.toRows)
private def box19941_17_gram228_run0 : Option (Grid 12) := box19941_17_gram228_run0Rows.map Grid.ofRows
private theorem box19941_17_gram228_run0_eq : (box19941_17_gram226_right.bind (run row19941Orientation.signs 32 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b074bab6a76175a6746052653274b164b150b1b671b7417541637074bab07375b1b7a1b741703175ba74ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731)) = box19941_17_gram228_run0 := by decide +kernel

private def box19941_17_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram228_run0.bind (run row19941Orientation.signs 11 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b0))).map Grid.toRows)
private def box19941_17_gram228_run32 : Option (Grid 12) := box19941_17_gram228_run32Rows.map Grid.ofRows
private theorem box19941_17_gram228_run32_eq : (box19941_17_gram228_run0.bind (run row19941Orientation.signs 11 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b0)) = box19941_17_gram228_run32 := by decide +kernel

private theorem box19941_17_gram228_run : box19941_17_gram226_right.bind (run row19941Orientation.signs 43 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b074bab6a76175a6746052653274b164b150b1b671b7417541637074bab07375b1b7a1b741703175ba74ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731) = box19941_17_gram228_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b074bab6a76175a6746052653274b164b150b1b671b7417541637074bab07375b1b7a1b741703175ba74ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731 box19941_17_gram228_run0_eq (box19941_17_gram228_run32_eq)

def box19941_17_gram228 : Tree 12 := .close 43 0x61ba61a7a1b461b4b674a67464b1b671b471b74161b074bab6a76175a6746052653274b164b150b1b671b7417541637074bab07375b1b7a1b741703175ba74ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731
private theorem box19941_17_gram228_checked : box19941_17_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram228_run (by decide +kernel)

def box19941_17_gram226 : Tree 12 := .split 3 0x75ba74bab731 1 11 (80379861973070) box19941_17_gram227 box19941_17_gram228
private theorem box19941_17_gram226_checked : box19941_17_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram226_run box19941_17_gram226_left_eq box19941_17_gram226_right_eq box19941_17_gram227_checked box19941_17_gram228_checked

private def box19941_17_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram225_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_17_gram229_run0 : Option (Grid 12) := box19941_17_gram229_run0Rows.map Grid.ofRows
private theorem box19941_17_gram229_run0_eq : (box19941_17_gram225_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_17_gram229_run0 := by decide +kernel

private theorem box19941_17_gram229_run : box19941_17_gram225_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_17_gram229_run0 :=
  box19941_17_gram229_run0_eq

def box19941_17_gram229 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_17_gram229_checked : box19941_17_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram229_run (by decide +kernel)

def box19941_17_gram225 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-91901038730147) box19941_17_gram226 box19941_17_gram229
private theorem box19941_17_gram225_checked : box19941_17_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram225_run box19941_17_gram225_left_eq box19941_17_gram225_right_eq box19941_17_gram226_checked box19941_17_gram229_checked

private def box19941_17_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_17_gram230_run0 : Option (Grid 12) := box19941_17_gram230_run0Rows.map Grid.ofRows
private theorem box19941_17_gram230_run0_eq : (box19941_17_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_17_gram230_run0 := by decide +kernel

private theorem box19941_17_gram230_run : box19941_17_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_17_gram230_run0 :=
  box19941_17_gram230_run0_eq

private def box19941_17_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram230_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram230_left : Option (Grid 12) := box19941_17_gram230_leftRows.map Grid.ofRows
private theorem box19941_17_gram230_left_eq : splitChild? row19941Orientation.signs box19941_17_gram230_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram230_left := by decide +kernel

private def box19941_17_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram230_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram230_right : Option (Grid 12) := box19941_17_gram230_rightRows.map Grid.ofRows
private theorem box19941_17_gram230_right_eq : splitChild? row19941Orientation.signs box19941_17_gram230_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram230_right := by decide +kernel

private def box19941_17_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram230_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731))).map Grid.toRows)
private def box19941_17_gram231_run0 : Option (Grid 12) := box19941_17_gram231_run0Rows.map Grid.ofRows
private theorem box19941_17_gram231_run0_eq : (box19941_17_gram230_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731)) = box19941_17_gram231_run0 := by decide +kernel

private theorem box19941_17_gram231_run : box19941_17_gram230_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731) = box19941_17_gram231_run0 :=
  box19941_17_gram231_run0_eq

def box19941_17_gram231 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174bab731
private theorem box19941_17_gram231_checked : box19941_17_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram231_run (by decide +kernel)

private def box19941_17_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram230_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_17_gram232_run0 : Option (Grid 12) := box19941_17_gram232_run0Rows.map Grid.ofRows
private theorem box19941_17_gram232_run0_eq : (box19941_17_gram230_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_17_gram232_run0 := by decide +kernel

private theorem box19941_17_gram232_run : box19941_17_gram230_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_17_gram232_run0 :=
  box19941_17_gram232_run0_eq

def box19941_17_gram232 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_17_gram232_checked : box19941_17_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram232_run (by decide +kernel)

def box19941_17_gram230 : Tree 12 := .split 1 0xa1b4 3 11 (-91901038730147) box19941_17_gram231 box19941_17_gram232
private theorem box19941_17_gram230_checked : box19941_17_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram230_run box19941_17_gram230_left_eq box19941_17_gram230_right_eq box19941_17_gram231_checked box19941_17_gram232_checked

def box19941_17_gram224 : Tree 12 := .split 1 0xb251 4 11 (91901038730146) box19941_17_gram225 box19941_17_gram230
private theorem box19941_17_gram224_checked : box19941_17_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram224_run box19941_17_gram224_left_eq box19941_17_gram224_right_eq box19941_17_gram225_checked box19941_17_gram230_checked

private def box19941_17_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram223_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram233_run0 : Option (Grid 12) := box19941_17_gram233_run0Rows.map Grid.ofRows
private theorem box19941_17_gram233_run0_eq : (box19941_17_gram223_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731)) = box19941_17_gram233_run0 := by decide +kernel

private theorem box19941_17_gram233_run : box19941_17_gram223_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731) = box19941_17_gram233_run0 :=
  box19941_17_gram233_run0_eq

private def box19941_17_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram233_run0 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram233_left : Option (Grid 12) := box19941_17_gram233_leftRows.map Grid.ofRows
private theorem box19941_17_gram233_left_eq : splitChild? row19941Orientation.signs box19941_17_gram233_run0 0 0 4 11 (91901038730146) false = box19941_17_gram233_left := by decide +kernel

private def box19941_17_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram233_run0 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram233_right : Option (Grid 12) := box19941_17_gram233_rightRows.map Grid.ofRows
private theorem box19941_17_gram233_right_eq : splitChild? row19941Orientation.signs box19941_17_gram233_run0 0 0 4 11 (91901038730146) true = box19941_17_gram233_right := by decide +kernel

private def box19941_17_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram233_left.bind (run row19941Orientation.signs 32 0x74baa37575b470b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474bab75475ba74bab75474bab75474bab754a341743043517541a5b4a1b454b1))).map Grid.toRows)
private def box19941_17_gram234_run0 : Option (Grid 12) := box19941_17_gram234_run0Rows.map Grid.ofRows
private theorem box19941_17_gram234_run0_eq : (box19941_17_gram233_left.bind (run row19941Orientation.signs 32 0x74baa37575b470b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474bab75475ba74bab75474bab75474bab754a341743043517541a5b4a1b454b1)) = box19941_17_gram234_run0 := by decide +kernel

private def box19941_17_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram234_run0.bind (run row19941Orientation.signs 3 0x74baa37575b4))).map Grid.toRows)
private def box19941_17_gram234_run32 : Option (Grid 12) := box19941_17_gram234_run32Rows.map Grid.ofRows
private theorem box19941_17_gram234_run32_eq : (box19941_17_gram234_run0.bind (run row19941Orientation.signs 3 0x74baa37575b4)) = box19941_17_gram234_run32 := by decide +kernel

private theorem box19941_17_gram234_run : box19941_17_gram233_left.bind (run row19941Orientation.signs 35 0x74baa37575b470b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474bab75475ba74bab75474bab75474bab754a341743043517541a5b4a1b454b1) = box19941_17_gram234_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x74baa37575b470b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474bab75475ba74bab75474bab75474bab754a341743043517541a5b4a1b454b1 box19941_17_gram234_run0_eq (box19941_17_gram234_run32_eq)

private def box19941_17_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram234_run32 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram234_left : Option (Grid 12) := box19941_17_gram234_leftRows.map Grid.ofRows
private theorem box19941_17_gram234_left_eq : splitChild? row19941Orientation.signs box19941_17_gram234_run32 0 0 3 11 (-91901038730147) false = box19941_17_gram234_left := by decide +kernel

private def box19941_17_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram234_run32 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram234_right : Option (Grid 12) := box19941_17_gram234_rightRows.map Grid.ofRows
private theorem box19941_17_gram234_right_eq : splitChild? row19941Orientation.signs box19941_17_gram234_run32 0 0 3 11 (-91901038730147) true = box19941_17_gram234_right := by decide +kernel

private def box19941_17_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram234_left.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174ba65326571b7416320612074ba605250b1b74174bab073b741))).map Grid.toRows)
private def box19941_17_gram235_run0 : Option (Grid 12) := box19941_17_gram235_run0Rows.map Grid.ofRows
private theorem box19941_17_gram235_run0_eq : (box19941_17_gram234_left.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174ba65326571b7416320612074ba605250b1b74174bab073b741)) = box19941_17_gram235_run0 := by decide +kernel

private theorem box19941_17_gram235_run : box19941_17_gram234_left.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174ba65326571b7416320612074ba605250b1b74174bab073b741) = box19941_17_gram235_run0 :=
  box19941_17_gram235_run0_eq

private def box19941_17_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram235_run0 0 0 1 11 (103422215487222) false).map Grid.toRows)
private def box19941_17_gram235_left : Option (Grid 12) := box19941_17_gram235_leftRows.map Grid.ofRows
private theorem box19941_17_gram235_left_eq : splitChild? row19941Orientation.signs box19941_17_gram235_run0 0 0 1 11 (103422215487222) false = box19941_17_gram235_left := by decide +kernel

private def box19941_17_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram235_run0 0 0 1 11 (103422215487222) true).map Grid.toRows)
private def box19941_17_gram235_right : Option (Grid 12) := box19941_17_gram235_rightRows.map Grid.ofRows
private theorem box19941_17_gram235_right_eq : splitChild? row19941Orientation.signs box19941_17_gram235_run0 0 0 1 11 (103422215487222) true = box19941_17_gram235_right := by decide +kernel

private def box19941_17_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram235_left.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a6536152653264b163b0b6306120a3b7b6a7637561b460b4a674b632653264b1b671b741612074bab6a7637575b4a6536532a5b1b741632074baa1b4605254b150b1b051b741))).map Grid.toRows)
private def box19941_17_gram236_run0 : Option (Grid 12) := box19941_17_gram236_run0Rows.map Grid.ofRows
private theorem box19941_17_gram236_run0_eq : (box19941_17_gram235_left.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a6536152653264b163b0b6306120a3b7b6a7637561b460b4a674b632653264b1b671b741612074bab6a7637575b4a6536532a5b1b741632074baa1b4605254b150b1b051b741)) = box19941_17_gram236_run0 := by decide +kernel

private def box19941_17_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram236_run0.bind (run row19941Orientation.signs 8 0xa1b5a16561b4a563b653a65361526532))).map Grid.toRows)
private def box19941_17_gram236_run32 : Option (Grid 12) := box19941_17_gram236_run32Rows.map Grid.ofRows
private theorem box19941_17_gram236_run32_eq : (box19941_17_gram236_run0.bind (run row19941Orientation.signs 8 0xa1b5a16561b4a563b653a65361526532)) = box19941_17_gram236_run32 := by decide +kernel

private theorem box19941_17_gram236_run : box19941_17_gram235_left.bind (run row19941Orientation.signs 40 0xa1b5a16561b4a563b653a6536152653264b163b0b6306120a3b7b6a7637561b460b4a674b632653264b1b671b741612074bab6a7637575b4a6536532a5b1b741632074baa1b4605254b150b1b051b741) = box19941_17_gram236_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xa1b5a16561b4a563b653a6536152653264b163b0b6306120a3b7b6a7637561b460b4a674b632653264b1b671b741612074bab6a7637575b4a6536532a5b1b741632074baa1b4605254b150b1b051b741 box19941_17_gram236_run0_eq (box19941_17_gram236_run32_eq)

def box19941_17_gram236 : Tree 12 := .close 40 0xa1b5a16561b4a563b653a6536152653264b163b0b6306120a3b7b6a7637561b460b4a674b632653264b1b671b741612074bab6a7637575b4a6536532a5b1b741632074baa1b4605254b150b1b051b741
private theorem box19941_17_gram236_checked : box19941_17_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram236_run (by decide +kernel)

private def box19941_17_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram235_right.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b460b3a6536052653250b1b671b74174bab6a7a375637575b4b073a65361526532b741b34174ba637575b46532a5b1b741632074ba71ba605254b150b1b051b731))).map Grid.toRows)
private def box19941_17_gram237_run0 : Option (Grid 12) := box19941_17_gram237_run0Rows.map Grid.ofRows
private theorem box19941_17_gram237_run0_eq : (box19941_17_gram235_right.bind (run row19941Orientation.signs 32 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b460b3a6536052653250b1b671b74174bab6a7a375637575b4b073a65361526532b741b34174ba637575b46532a5b1b741632074ba71ba605254b150b1b051b731)) = box19941_17_gram237_run0 := by decide +kernel

private def box19941_17_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram237_run0.bind (run row19941Orientation.signs 15 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b4))).map Grid.toRows)
private def box19941_17_gram237_run32 : Option (Grid 12) := box19941_17_gram237_run32Rows.map Grid.ofRows
private theorem box19941_17_gram237_run32_eq : (box19941_17_gram237_run0.bind (run row19941Orientation.signs 15 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b4)) = box19941_17_gram237_run32 := by decide +kernel

private theorem box19941_17_gram237_run : box19941_17_gram235_right.bind (run row19941Orientation.signs 47 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b460b3a6536052653250b1b671b74174bab6a7a375637575b4b073a65361526532b741b34174ba637575b46532a5b1b741632074ba71ba605254b150b1b051b731) = box19941_17_gram237_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b460b3a6536052653250b1b671b74174bab6a7a375637575b4b073a65361526532b741b34174ba637575b46532a5b1b741632074ba71ba605254b150b1b051b731 box19941_17_gram237_run0_eq (box19941_17_gram237_run32_eq)

def box19941_17_gram237 : Tree 12 := .close 47 0xa1b5a16561b4a563b653a6536152653264b063b0b6a7a675a375637575b460b3a6536052653250b1b671b74174bab6a7a375637575b4b073a65361526532b741b34174ba637575b46532a5b1b741632074ba71ba605254b150b1b051b731
private theorem box19941_17_gram237_checked : box19941_17_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram237_run (by decide +kernel)

def box19941_17_gram235 : Tree 12 := .split 23 0x74bab74174bab74174bab74174bab74174bab74174ba65326571b7416320612074ba605250b1b74174bab073b741 1 11 (103422215487222) box19941_17_gram236 box19941_17_gram237
private theorem box19941_17_gram235_checked : box19941_17_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram235_run box19941_17_gram235_left_eq box19941_17_gram235_right_eq box19941_17_gram236_checked box19941_17_gram237_checked

private def box19941_17_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram234_right.bind (run row19941Orientation.signs 25 0x53626320321065a721b575b4a5b3a653b2535362605265325021b73021306320321074ba21b5a37575b4a5b3b073b253b741))).map Grid.toRows)
private def box19941_17_gram238_run0 : Option (Grid 12) := box19941_17_gram238_run0Rows.map Grid.ofRows
private theorem box19941_17_gram238_run0_eq : (box19941_17_gram234_right.bind (run row19941Orientation.signs 25 0x53626320321065a721b575b4a5b3a653b2535362605265325021b73021306320321074ba21b5a37575b4a5b3b073b253b741)) = box19941_17_gram238_run0 := by decide +kernel

private theorem box19941_17_gram238_run : box19941_17_gram234_right.bind (run row19941Orientation.signs 25 0x53626320321065a721b575b4a5b3a653b2535362605265325021b73021306320321074ba21b5a37575b4a5b3b073b253b741) = box19941_17_gram238_run0 :=
  box19941_17_gram238_run0_eq

def box19941_17_gram238 : Tree 12 := .close 25 0x53626320321065a721b575b4a5b3a653b2535362605265325021b73021306320321074ba21b5a37575b4a5b3b073b253b741
private theorem box19941_17_gram238_checked : box19941_17_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram234_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram238_run (by decide +kernel)

def box19941_17_gram234 : Tree 12 := .split 35 0x74baa37575b470b4b75474ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474bab75475ba74bab75474bab75474bab754a341743043517541a5b4a1b454b1 3 11 (-91901038730147) box19941_17_gram235 box19941_17_gram238
private theorem box19941_17_gram234_checked : box19941_17_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram233_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram234_run box19941_17_gram234_left_eq box19941_17_gram234_right_eq box19941_17_gram235_checked box19941_17_gram238_checked

private def box19941_17_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram233_right.bind (run row19941Orientation.signs 4 0xa354a5b4a1b454b1))).map Grid.toRows)
private def box19941_17_gram239_run0 : Option (Grid 12) := box19941_17_gram239_run0Rows.map Grid.ofRows
private theorem box19941_17_gram239_run0_eq : (box19941_17_gram233_right.bind (run row19941Orientation.signs 4 0xa354a5b4a1b454b1)) = box19941_17_gram239_run0 := by decide +kernel

private theorem box19941_17_gram239_run : box19941_17_gram233_right.bind (run row19941Orientation.signs 4 0xa354a5b4a1b454b1) = box19941_17_gram239_run0 :=
  box19941_17_gram239_run0_eq

private def box19941_17_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram239_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram239_left : Option (Grid 12) := box19941_17_gram239_leftRows.map Grid.ofRows
private theorem box19941_17_gram239_left_eq : splitChild? row19941Orientation.signs box19941_17_gram239_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram239_left := by decide +kernel

private def box19941_17_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram239_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram239_right : Option (Grid 12) := box19941_17_gram239_rightRows.map Grid.ofRows
private theorem box19941_17_gram239_right_eq : splitChild? row19941Orientation.signs box19941_17_gram239_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram239_right := by decide +kernel

private def box19941_17_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram239_left.bind (run row19941Orientation.signs 32 0x91727291927197617261612061b9b6a760b46194b974b674a6749174605250b1b74164b074bab6a764a797b4a674b073b741703174bab7a17081b74174ba71ba81b3b731))).map Grid.toRows)
private def box19941_17_gram240_run0 : Option (Grid 12) := box19941_17_gram240_run0Rows.map Grid.ofRows
private theorem box19941_17_gram240_run0_eq : (box19941_17_gram239_left.bind (run row19941Orientation.signs 32 0x91727291927197617261612061b9b6a760b46194b974b674a6749174605250b1b74164b074bab6a764a797b4a674b073b741703174bab7a17081b74174ba71ba81b3b731)) = box19941_17_gram240_run0 := by decide +kernel

private def box19941_17_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram240_run0.bind (run row19941Orientation.signs 2 0x91727291))).map Grid.toRows)
private def box19941_17_gram240_run32 : Option (Grid 12) := box19941_17_gram240_run32Rows.map Grid.ofRows
private theorem box19941_17_gram240_run32_eq : (box19941_17_gram240_run0.bind (run row19941Orientation.signs 2 0x91727291)) = box19941_17_gram240_run32 := by decide +kernel

private theorem box19941_17_gram240_run : box19941_17_gram239_left.bind (run row19941Orientation.signs 34 0x91727291927197617261612061b9b6a760b46194b974b674a6749174605250b1b74164b074bab6a764a797b4a674b073b741703174bab7a17081b74174ba71ba81b3b731) = box19941_17_gram240_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x91727291927197617261612061b9b6a760b46194b974b674a6749174605250b1b74164b074bab6a764a797b4a674b073b741703174bab7a17081b74174ba71ba81b3b731 box19941_17_gram240_run0_eq (box19941_17_gram240_run32_eq)

def box19941_17_gram240 : Tree 12 := .close 34 0x91727291927197617261612061b9b6a760b46194b974b674a6749174605250b1b74164b074bab6a764a797b4a674b073b741703174bab7a17081b74174ba71ba81b3b731
private theorem box19941_17_gram240_checked : box19941_17_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram239_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram240_run (by decide +kernel)

private def box19941_17_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram239_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a37575b4b754a5b3a2b372b3a653b2537253536275326532a2b1753121306320321074ba21b5a354a5b372b3b253536260526532b721502121306320321043ba21b5a354a5b372b3b253))).map Grid.toRows)
private def box19941_17_gram241_run0 : Option (Grid 12) := box19941_17_gram241_run0Rows.map Grid.ofRows
private theorem box19941_17_gram241_run0_eq : (box19941_17_gram239_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a37575b4b754a5b3a2b372b3a653b2537253536275326532a2b1753121306320321074ba21b5a354a5b372b3b253536260526532b721502121306320321043ba21b5a354a5b372b3b253)) = box19941_17_gram241_run0 := by decide +kernel

private def box19941_17_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram241_run0.bind (run row19941Orientation.signs 9 0x321032ba21baa276a37575b4b754a5b3a2b3))).map Grid.toRows)
private def box19941_17_gram241_run32 : Option (Grid 12) := box19941_17_gram241_run32Rows.map Grid.ofRows
private theorem box19941_17_gram241_run32_eq : (box19941_17_gram241_run0.bind (run row19941Orientation.signs 9 0x321032ba21baa276a37575b4b754a5b3a2b3)) = box19941_17_gram241_run32 := by decide +kernel

private theorem box19941_17_gram241_run : box19941_17_gram239_right.bind (run row19941Orientation.signs 41 0x321032ba21baa276a37575b4b754a5b3a2b372b3a653b2537253536275326532a2b1753121306320321074ba21b5a354a5b372b3b253536260526532b721502121306320321043ba21b5a354a5b372b3b253) = box19941_17_gram241_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x321032ba21baa276a37575b4b754a5b3a2b372b3a653b2537253536275326532a2b1753121306320321074ba21b5a354a5b372b3b253536260526532b721502121306320321043ba21b5a354a5b372b3b253 box19941_17_gram241_run0_eq (box19941_17_gram241_run32_eq)

def box19941_17_gram241 : Tree 12 := .close 41 0x321032ba21baa276a37575b4b754a5b3a2b372b3a653b2537253536275326532a2b1753121306320321074ba21b5a354a5b372b3b253536260526532b721502121306320321043ba21b5a354a5b372b3b253
private theorem box19941_17_gram241_checked : box19941_17_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram241_run (by decide +kernel)

def box19941_17_gram239 : Tree 12 := .split 4 0xa354a5b4a1b454b1 3 11 (-91901038730147) box19941_17_gram240 box19941_17_gram241
private theorem box19941_17_gram239_checked : box19941_17_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram233_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram239_run box19941_17_gram239_left_eq box19941_17_gram239_right_eq box19941_17_gram240_checked box19941_17_gram241_checked

def box19941_17_gram233 : Tree 12 := .split 7 0x4351a2b5b25354b1b251b051b731 4 11 (91901038730146) box19941_17_gram234 box19941_17_gram239
private theorem box19941_17_gram233_checked : box19941_17_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram223_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram233_run box19941_17_gram233_left_eq box19941_17_gram233_right_eq box19941_17_gram234_checked box19941_17_gram239_checked

def box19941_17_gram223 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram224 box19941_17_gram233
theorem box19941_17_gram223_checked : box19941_17_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram223_run box19941_17_gram223_left_eq box19941_17_gram223_right_eq box19941_17_gram224_checked box19941_17_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

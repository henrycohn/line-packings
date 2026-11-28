module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram0_right.bind (run row19941Orientation.signs 10 0x75326571823061207253615360526032b3515021))).map Grid.toRows)
private def box19941_11_gram218_run0 : Option (Grid 12) := box19941_11_gram218_run0Rows.map Grid.ofRows
private theorem box19941_11_gram218_run0_eq : (box19941_11_gram0_right.bind (run row19941Orientation.signs 10 0x75326571823061207253615360526032b3515021)) = box19941_11_gram218_run0 := by decide +kernel

private theorem box19941_11_gram218_run : box19941_11_gram0_right.bind (run row19941Orientation.signs 10 0x75326571823061207253615360526032b3515021) = box19941_11_gram218_run0 :=
  box19941_11_gram218_run0_eq

private def box19941_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_run0 0 0 4 11 (112764043649813) false).map Grid.toRows)
private def box19941_11_gram218_left : Option (Grid 12) := box19941_11_gram218_leftRows.map Grid.ofRows
private theorem box19941_11_gram218_left_eq : splitChild? row19941Orientation.signs box19941_11_gram218_run0 0 0 4 11 (112764043649813) false = box19941_11_gram218_left := by decide +kernel

private def box19941_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_run0 0 0 4 11 (112764043649813) true).map Grid.toRows)
private def box19941_11_gram218_right : Option (Grid 12) := box19941_11_gram218_rightRows.map Grid.ofRows
private theorem box19941_11_gram218_right_eq : splitChild? row19941Orientation.signs box19941_11_gram218_run0 0 0 4 11 (112764043649813) true = box19941_11_gram218_right := by decide +kernel

private theorem box19941_11_gram219_run : box19941_11_gram218_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram218_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram218_left

private def box19941_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_left 0 0 3 11 (-81017976729520) false).map Grid.toRows)
private def box19941_11_gram219_left : Option (Grid 12) := box19941_11_gram219_leftRows.map Grid.ofRows
private theorem box19941_11_gram219_left_eq : splitChild? row19941Orientation.signs box19941_11_gram218_left 0 0 3 11 (-81017976729520) false = box19941_11_gram219_left := by decide +kernel

private def box19941_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_left 0 0 3 11 (-81017976729520) true).map Grid.toRows)
private def box19941_11_gram219_right : Option (Grid 12) := box19941_11_gram219_rightRows.map Grid.ofRows
private theorem box19941_11_gram219_right_eq : splitChild? row19941Orientation.signs box19941_11_gram218_left 0 0 3 11 (-81017976729520) true = box19941_11_gram219_right := by decide +kernel

private theorem box19941_11_gram220_run : box19941_11_gram219_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram219_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram219_left

private def box19941_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram219_left 0 0 4 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram220_left : Option (Grid 12) := box19941_11_gram220_leftRows.map Grid.ofRows
private theorem box19941_11_gram220_left_eq : splitChild? row19941Orientation.signs box19941_11_gram219_left 0 0 4 11 (66143816184664) false = box19941_11_gram220_left := by decide +kernel

private def box19941_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram219_left 0 0 4 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram220_right : Option (Grid 12) := box19941_11_gram220_rightRows.map Grid.ofRows
private theorem box19941_11_gram220_right_eq : splitChild? row19941Orientation.signs box19941_11_gram219_left 0 0 4 11 (66143816184664) true = box19941_11_gram220_right := by decide +kernel

private def box19941_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram220_left.bind (run row19941Orientation.signs 2 0xa1b4b041))).map Grid.toRows)
private def box19941_11_gram221_run0 : Option (Grid 12) := box19941_11_gram221_run0Rows.map Grid.ofRows
private theorem box19941_11_gram221_run0_eq : (box19941_11_gram220_left.bind (run row19941Orientation.signs 2 0xa1b4b041)) = box19941_11_gram221_run0 := by decide +kernel

private theorem box19941_11_gram221_run : box19941_11_gram220_left.bind (run row19941Orientation.signs 2 0xa1b4b041) = box19941_11_gram221_run0 :=
  box19941_11_gram221_run0_eq

private def box19941_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram221_run0 0 0 1 11 (147536288704764) false).map Grid.toRows)
private def box19941_11_gram221_left : Option (Grid 12) := box19941_11_gram221_leftRows.map Grid.ofRows
private theorem box19941_11_gram221_left_eq : splitChild? row19941Orientation.signs box19941_11_gram221_run0 0 0 1 11 (147536288704764) false = box19941_11_gram221_left := by decide +kernel

private def box19941_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram221_run0 0 0 1 11 (147536288704764) true).map Grid.toRows)
private def box19941_11_gram221_right : Option (Grid 12) := box19941_11_gram221_rightRows.map Grid.ofRows
private theorem box19941_11_gram221_right_eq : splitChild? row19941Orientation.signs box19941_11_gram221_run0 0 0 1 11 (147536288704764) true = box19941_11_gram221_right := by decide +kernel

private def box19941_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram221_left.bind (run row19941Orientation.signs 8 0xa3414351a2b5a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_11_gram222_run0 : Option (Grid 12) := box19941_11_gram222_run0Rows.map Grid.ofRows
private theorem box19941_11_gram222_run0_eq : (box19941_11_gram221_left.bind (run row19941Orientation.signs 8 0xa3414351a2b5a5b154b1b251b051b731)) = box19941_11_gram222_run0 := by decide +kernel

private theorem box19941_11_gram222_run : box19941_11_gram221_left.bind (run row19941Orientation.signs 8 0xa3414351a2b5a5b154b1b251b051b731) = box19941_11_gram222_run0 :=
  box19941_11_gram222_run0_eq

private def box19941_11_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram222_run0 0 0 3 11 (-105827448514638) false).map Grid.toRows)
private def box19941_11_gram222_left : Option (Grid 12) := box19941_11_gram222_leftRows.map Grid.ofRows
private theorem box19941_11_gram222_left_eq : splitChild? row19941Orientation.signs box19941_11_gram222_run0 0 0 3 11 (-105827448514638) false = box19941_11_gram222_left := by decide +kernel

private def box19941_11_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram222_run0 0 0 3 11 (-105827448514638) true).map Grid.toRows)
private def box19941_11_gram222_right : Option (Grid 12) := box19941_11_gram222_rightRows.map Grid.ofRows
private theorem box19941_11_gram222_right_eq : splitChild? row19941Orientation.signs box19941_11_gram222_run0 0 0 3 11 (-105827448514638) true = box19941_11_gram222_right := by decide +kernel

private def box19941_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram222_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram223_run0 : Option (Grid 12) := box19941_11_gram223_run0Rows.map Grid.ofRows
private theorem box19941_11_gram223_run0_eq : (box19941_11_gram222_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram223_run0 := by decide +kernel

private theorem box19941_11_gram223_run : box19941_11_gram222_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram223_run0 :=
  box19941_11_gram223_run0_eq

def box19941_11_gram223 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram223_checked : box19941_11_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram222_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram223_run (by decide +kernel)

private def box19941_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram222_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_11_gram224_run0 : Option (Grid 12) := box19941_11_gram224_run0Rows.map Grid.ofRows
private theorem box19941_11_gram224_run0_eq : (box19941_11_gram222_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253)) = box19941_11_gram224_run0 := by decide +kernel

private theorem box19941_11_gram224_run : box19941_11_gram222_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253) = box19941_11_gram224_run0 :=
  box19941_11_gram224_run0_eq

private def box19941_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram224_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram224_left : Option (Grid 12) := box19941_11_gram224_leftRows.map Grid.ofRows
private theorem box19941_11_gram224_left_eq : splitChild? row19941Orientation.signs box19941_11_gram224_run0 0 0 4 11 (42833702452090) false = box19941_11_gram224_left := by decide +kernel

private def box19941_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram224_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram224_right : Option (Grid 12) := box19941_11_gram224_rightRows.map Grid.ofRows
private theorem box19941_11_gram224_right_eq : splitChild? row19941Orientation.signs box19941_11_gram224_run0 0 0 4 11 (42833702452090) true = box19941_11_gram224_right := by decide +kernel

private def box19941_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram224_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_11_gram225_run0 : Option (Grid 12) := box19941_11_gram225_run0Rows.map Grid.ofRows
private theorem box19941_11_gram225_run0_eq : (box19941_11_gram224_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_11_gram225_run0 := by decide +kernel

private theorem box19941_11_gram225_run : box19941_11_gram224_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_11_gram225_run0 :=
  box19941_11_gram225_run0_eq

def box19941_11_gram225 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_11_gram225_checked : box19941_11_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram224_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram225_run (by decide +kernel)

private def box19941_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram224_right.bind (run row19941Orientation.signs 9 0xa653653263206052b041403174ba43ba50b4))).map Grid.toRows)
private def box19941_11_gram226_run0 : Option (Grid 12) := box19941_11_gram226_run0Rows.map Grid.ofRows
private theorem box19941_11_gram226_run0_eq : (box19941_11_gram224_right.bind (run row19941Orientation.signs 9 0xa653653263206052b041403174ba43ba50b4)) = box19941_11_gram226_run0 := by decide +kernel

private theorem box19941_11_gram226_run : box19941_11_gram224_right.bind (run row19941Orientation.signs 9 0xa653653263206052b041403174ba43ba50b4) = box19941_11_gram226_run0 :=
  box19941_11_gram226_run0_eq

private def box19941_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram226_run0 0 0 1 11 (130150166177288) false).map Grid.toRows)
private def box19941_11_gram226_left : Option (Grid 12) := box19941_11_gram226_leftRows.map Grid.ofRows
private theorem box19941_11_gram226_left_eq : splitChild? row19941Orientation.signs box19941_11_gram226_run0 0 0 1 11 (130150166177288) false = box19941_11_gram226_left := by decide +kernel

private def box19941_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram226_run0 0 0 1 11 (130150166177288) true).map Grid.toRows)
private def box19941_11_gram226_right : Option (Grid 12) := box19941_11_gram226_rightRows.map Grid.ofRows
private theorem box19941_11_gram226_right_eq : splitChild? row19941Orientation.signs box19941_11_gram226_run0 0 0 1 11 (130150166177288) true = box19941_11_gram226_right := by decide +kernel

private def box19941_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram226_left.bind (run row19941Orientation.signs 32 0xa36263b06375b6326532b6a7a675637560b4a6326532b6a7a276637575b4a632653274baa276637575b4b754a2536532a341632074ba75b4b754745360524351a5b475b450b454b1b051))).map Grid.toRows)
private def box19941_11_gram227_run0 : Option (Grid 12) := box19941_11_gram227_run0Rows.map Grid.ofRows
private theorem box19941_11_gram227_run0_eq : (box19941_11_gram226_left.bind (run row19941Orientation.signs 32 0xa36263b06375b6326532b6a7a675637560b4a6326532b6a7a276637575b4a632653274baa276637575b4b754a2536532a341632074ba75b4b754745360524351a5b475b450b454b1b051)) = box19941_11_gram227_run0 := by decide +kernel

private def box19941_11_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram227_run0.bind (run row19941Orientation.signs 5 0xa36263b06375b6326532))).map Grid.toRows)
private def box19941_11_gram227_run32 : Option (Grid 12) := box19941_11_gram227_run32Rows.map Grid.ofRows
private theorem box19941_11_gram227_run32_eq : (box19941_11_gram227_run0.bind (run row19941Orientation.signs 5 0xa36263b06375b6326532)) = box19941_11_gram227_run32 := by decide +kernel

private theorem box19941_11_gram227_run : box19941_11_gram226_left.bind (run row19941Orientation.signs 37 0xa36263b06375b6326532b6a7a675637560b4a6326532b6a7a276637575b4a632653274baa276637575b4b754a2536532a341632074ba75b4b754745360524351a5b475b450b454b1b051) = box19941_11_gram227_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa36263b06375b6326532b6a7a675637560b4a6326532b6a7a276637575b4a632653274baa276637575b4b754a2536532a341632074ba75b4b754745360524351a5b475b450b454b1b051 box19941_11_gram227_run0_eq (box19941_11_gram227_run32_eq)

def box19941_11_gram227 : Tree 12 := .close 37 0xa36263b06375b6326532b6a7a675637560b4a6326532b6a7a276637575b4a632653274baa276637575b4b754a2536532a341632074ba75b4b754745360524351a5b475b450b454b1b051
private theorem box19941_11_gram227_checked : box19941_11_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram226_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram227_run (by decide +kernel)

private def box19941_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram226_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram228_run0 : Option (Grid 12) := box19941_11_gram228_run0Rows.map Grid.ofRows
private theorem box19941_11_gram228_run0_eq : (box19941_11_gram226_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram228_run0 := by decide +kernel

private theorem box19941_11_gram228_run : box19941_11_gram226_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram228_run0 :=
  box19941_11_gram228_run0_eq

def box19941_11_gram228 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram228_checked : box19941_11_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram228_run (by decide +kernel)

def box19941_11_gram226 : Tree 12 := .split 9 0xa653653263206052b041403174ba43ba50b4 1 11 (130150166177288) box19941_11_gram227 box19941_11_gram228
private theorem box19941_11_gram226_checked : box19941_11_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram226_run box19941_11_gram226_left_eq box19941_11_gram226_right_eq box19941_11_gram227_checked box19941_11_gram228_checked

def box19941_11_gram224 : Tree 12 := .split 5 0xa5b3a532a2b372b3b253 4 11 (42833702452090) box19941_11_gram225 box19941_11_gram226
private theorem box19941_11_gram224_checked : box19941_11_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram222_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram224_run box19941_11_gram224_left_eq box19941_11_gram224_right_eq box19941_11_gram225_checked box19941_11_gram226_checked

def box19941_11_gram222 : Tree 12 := .split 8 0xa3414351a2b5a5b154b1b251b051b731 3 11 (-105827448514638) box19941_11_gram223 box19941_11_gram224
private theorem box19941_11_gram222_checked : box19941_11_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram221_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram222_run box19941_11_gram222_left_eq box19941_11_gram222_right_eq box19941_11_gram223_checked box19941_11_gram224_checked

private def box19941_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram221_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram229_run0 : Option (Grid 12) := box19941_11_gram229_run0Rows.map Grid.ofRows
private theorem box19941_11_gram229_run0_eq : (box19941_11_gram221_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram229_run0 := by decide +kernel

private theorem box19941_11_gram229_run : box19941_11_gram221_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram229_run0 :=
  box19941_11_gram229_run0_eq

def box19941_11_gram229 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram229_checked : box19941_11_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram229_run (by decide +kernel)

def box19941_11_gram221 : Tree 12 := .split 2 0xa1b4b041 1 11 (147536288704764) box19941_11_gram222 box19941_11_gram229
private theorem box19941_11_gram221_checked : box19941_11_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram220_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram221_run box19941_11_gram221_left_eq box19941_11_gram221_right_eq box19941_11_gram222_checked box19941_11_gram229_checked

private def box19941_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram220_right.bind (run row19941Orientation.signs 6 0x74ba4351b251b731b15354b1))).map Grid.toRows)
private def box19941_11_gram230_run0 : Option (Grid 12) := box19941_11_gram230_run0Rows.map Grid.ofRows
private theorem box19941_11_gram230_run0_eq : (box19941_11_gram220_right.bind (run row19941Orientation.signs 6 0x74ba4351b251b731b15354b1)) = box19941_11_gram230_run0 := by decide +kernel

private theorem box19941_11_gram230_run : box19941_11_gram220_right.bind (run row19941Orientation.signs 6 0x74ba4351b251b731b15354b1) = box19941_11_gram230_run0 :=
  box19941_11_gram230_run0_eq

private def box19941_11_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram230_run0 0 0 1 11 (145815546446329) false).map Grid.toRows)
private def box19941_11_gram230_left : Option (Grid 12) := box19941_11_gram230_leftRows.map Grid.ofRows
private theorem box19941_11_gram230_left_eq : splitChild? row19941Orientation.signs box19941_11_gram230_run0 0 0 1 11 (145815546446329) false = box19941_11_gram230_left := by decide +kernel

private def box19941_11_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram230_run0 0 0 1 11 (145815546446329) true).map Grid.toRows)
private def box19941_11_gram230_right : Option (Grid 12) := box19941_11_gram230_rightRows.map Grid.ofRows
private theorem box19941_11_gram230_right_eq : splitChild? row19941Orientation.signs box19941_11_gram230_run0 0 0 1 11 (145815546446329) true = box19941_11_gram230_right := by decide +kernel

private def box19941_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram230_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731))).map Grid.toRows)
private def box19941_11_gram231_run0 : Option (Grid 12) := box19941_11_gram231_run0Rows.map Grid.ofRows
private theorem box19941_11_gram231_run0_eq : (box19941_11_gram230_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731)) = box19941_11_gram231_run0 := by decide +kernel

private theorem box19941_11_gram231_run : box19941_11_gram230_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731) = box19941_11_gram231_run0 :=
  box19941_11_gram231_run0_eq

private def box19941_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram231_run0 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram231_left : Option (Grid 12) := box19941_11_gram231_leftRows.map Grid.ofRows
private theorem box19941_11_gram231_left_eq : splitChild? row19941Orientation.signs box19941_11_gram231_run0 0 0 4 11 (89453929917238) false = box19941_11_gram231_left := by decide +kernel

private def box19941_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram231_run0 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram231_right : Option (Grid 12) := box19941_11_gram231_rightRows.map Grid.ofRows
private theorem box19941_11_gram231_right_eq : splitChild? row19941Orientation.signs box19941_11_gram231_run0 0 0 4 11 (89453929917238) true = box19941_11_gram231_right := by decide +kernel

private def box19941_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram231_left.bind (run row19941Orientation.signs 10 0x74baa37575b4b75474bab754a5b475b4a35454b1))).map Grid.toRows)
private def box19941_11_gram232_run0 : Option (Grid 12) := box19941_11_gram232_run0Rows.map Grid.ofRows
private theorem box19941_11_gram232_run0_eq : (box19941_11_gram231_left.bind (run row19941Orientation.signs 10 0x74baa37575b4b75474bab754a5b475b4a35454b1)) = box19941_11_gram232_run0 := by decide +kernel

private theorem box19941_11_gram232_run : box19941_11_gram231_left.bind (run row19941Orientation.signs 10 0x74baa37575b4b75474bab754a5b475b4a35454b1) = box19941_11_gram232_run0 :=
  box19941_11_gram232_run0_eq

private def box19941_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram232_run0 0 0 1 11 (129289795048071) false).map Grid.toRows)
private def box19941_11_gram232_left : Option (Grid 12) := box19941_11_gram232_leftRows.map Grid.ofRows
private theorem box19941_11_gram232_left_eq : splitChild? row19941Orientation.signs box19941_11_gram232_run0 0 0 1 11 (129289795048071) false = box19941_11_gram232_left := by decide +kernel

private def box19941_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram232_run0 0 0 1 11 (129289795048071) true).map Grid.toRows)
private def box19941_11_gram232_right : Option (Grid 12) := box19941_11_gram232_rightRows.map Grid.ofRows
private theorem box19941_11_gram232_right_eq : splitChild? row19941Orientation.signs box19941_11_gram232_run0 0 0 1 11 (129289795048071) true = box19941_11_gram232_right := by decide +kernel

private def box19941_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram232_left.bind (run row19941Orientation.signs 25 0x5362635265a7a632a276a375637575b4a6537253653265716320612074baa375a5b475b4b754a2b3b253605254b150b1b341))).map Grid.toRows)
private def box19941_11_gram233_run0 : Option (Grid 12) := box19941_11_gram233_run0Rows.map Grid.ofRows
private theorem box19941_11_gram233_run0_eq : (box19941_11_gram232_left.bind (run row19941Orientation.signs 25 0x5362635265a7a632a276a375637575b4a6537253653265716320612074baa375a5b475b4b754a2b3b253605254b150b1b341)) = box19941_11_gram233_run0 := by decide +kernel

private theorem box19941_11_gram233_run : box19941_11_gram232_left.bind (run row19941Orientation.signs 25 0x5362635265a7a632a276a375637575b4a6537253653265716320612074baa375a5b475b4b754a2b3b253605254b150b1b341) = box19941_11_gram233_run0 :=
  box19941_11_gram233_run0_eq

def box19941_11_gram233 : Tree 12 := .close 25 0x5362635265a7a632a276a375637575b4a6537253653265716320612074baa375a5b475b4b754a2b3b253605254b150b1b341
private theorem box19941_11_gram233_checked : box19941_11_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram232_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram233_run (by decide +kernel)

private def box19941_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram232_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram234_run0 : Option (Grid 12) := box19941_11_gram234_run0Rows.map Grid.ofRows
private theorem box19941_11_gram234_run0_eq : (box19941_11_gram232_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram234_run0 := by decide +kernel

private theorem box19941_11_gram234_run : box19941_11_gram232_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram234_run0 :=
  box19941_11_gram234_run0_eq

def box19941_11_gram234 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram234_checked : box19941_11_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram234_run (by decide +kernel)

def box19941_11_gram232 : Tree 12 := .split 10 0x74baa37575b4b75474bab754a5b475b4a35454b1 1 11 (129289795048071) box19941_11_gram233 box19941_11_gram234
private theorem box19941_11_gram232_checked : box19941_11_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram231_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram232_run box19941_11_gram232_left_eq box19941_11_gram232_right_eq box19941_11_gram233_checked box19941_11_gram234_checked

private def box19941_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram231_right.bind (run row19941Orientation.signs 14 0x64a774bab6a7a674b74164b074bab6a7b674a674b74174bab74174ba))).map Grid.toRows)
private def box19941_11_gram235_run0 : Option (Grid 12) := box19941_11_gram235_run0Rows.map Grid.ofRows
private theorem box19941_11_gram235_run0_eq : (box19941_11_gram231_right.bind (run row19941Orientation.signs 14 0x64a774bab6a7a674b74164b074bab6a7b674a674b74174bab74174ba)) = box19941_11_gram235_run0 := by decide +kernel

private theorem box19941_11_gram235_run : box19941_11_gram231_right.bind (run row19941Orientation.signs 14 0x64a774bab6a7a674b74164b074bab6a7b674a674b74174bab74174ba) = box19941_11_gram235_run0 :=
  box19941_11_gram235_run0_eq

private def box19941_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram235_run0 0 0 1 11 (129289795048071) false).map Grid.toRows)
private def box19941_11_gram235_left : Option (Grid 12) := box19941_11_gram235_leftRows.map Grid.ofRows
private theorem box19941_11_gram235_left_eq : splitChild? row19941Orientation.signs box19941_11_gram235_run0 0 0 1 11 (129289795048071) false = box19941_11_gram235_left := by decide +kernel

private def box19941_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram235_run0 0 0 1 11 (129289795048071) true).map Grid.toRows)
private def box19941_11_gram235_right : Option (Grid 12) := box19941_11_gram235_rightRows.map Grid.ofRows
private theorem box19941_11_gram235_right_eq : splitChild? row19941Orientation.signs box19941_11_gram235_run0 0 0 1 11 (129289795048071) true = box19941_11_gram235_right := by decide +kernel

private def box19941_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram235_left.bind (run row19941Orientation.signs 12 0x5362653263b865a7a5b475b4b674a67464b154b1b671b741))).map Grid.toRows)
private def box19941_11_gram236_run0 : Option (Grid 12) := box19941_11_gram236_run0Rows.map Grid.ofRows
private theorem box19941_11_gram236_run0_eq : (box19941_11_gram235_left.bind (run row19941Orientation.signs 12 0x5362653263b865a7a5b475b4b674a67464b154b1b671b741)) = box19941_11_gram236_run0 := by decide +kernel

private theorem box19941_11_gram236_run : box19941_11_gram235_left.bind (run row19941Orientation.signs 12 0x5362653263b865a7a5b475b4b674a67464b154b1b671b741) = box19941_11_gram236_run0 :=
  box19941_11_gram236_run0_eq

def box19941_11_gram236 : Tree 12 := .close 12 0x5362653263b865a7a5b475b4b674a67464b154b1b671b741
private theorem box19941_11_gram236_checked : box19941_11_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram236_run (by decide +kernel)

private def box19941_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram235_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram237_run0 : Option (Grid 12) := box19941_11_gram237_run0Rows.map Grid.ofRows
private theorem box19941_11_gram237_run0_eq : (box19941_11_gram235_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram237_run0 := by decide +kernel

private theorem box19941_11_gram237_run : box19941_11_gram235_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram237_run0 :=
  box19941_11_gram237_run0_eq

def box19941_11_gram237 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram237_checked : box19941_11_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram237_run (by decide +kernel)

def box19941_11_gram235 : Tree 12 := .split 14 0x64a774bab6a7a674b74164b074bab6a7b674a674b74174bab74174ba 1 11 (129289795048071) box19941_11_gram236 box19941_11_gram237
private theorem box19941_11_gram235_checked : box19941_11_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram231_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram235_run box19941_11_gram235_left_eq box19941_11_gram235_right_eq box19941_11_gram236_checked box19941_11_gram237_checked

def box19941_11_gram231 : Tree 12 := .split 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731 4 11 (89453929917238) box19941_11_gram232 box19941_11_gram235
private theorem box19941_11_gram231_checked : box19941_11_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram230_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram231_run box19941_11_gram231_left_eq box19941_11_gram231_right_eq box19941_11_gram232_checked box19941_11_gram235_checked

private def box19941_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram230_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram238_run0 : Option (Grid 12) := box19941_11_gram238_run0Rows.map Grid.ofRows
private theorem box19941_11_gram238_run0_eq : (box19941_11_gram230_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram238_run0 := by decide +kernel

private theorem box19941_11_gram238_run : box19941_11_gram230_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram238_run0 :=
  box19941_11_gram238_run0_eq

def box19941_11_gram238 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram238_checked : box19941_11_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram238_run (by decide +kernel)

def box19941_11_gram230 : Tree 12 := .split 6 0x74ba4351b251b731b15354b1 1 11 (145815546446329) box19941_11_gram231 box19941_11_gram238
private theorem box19941_11_gram230_checked : box19941_11_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram220_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram230_run box19941_11_gram230_left_eq box19941_11_gram230_right_eq box19941_11_gram231_checked box19941_11_gram238_checked

def box19941_11_gram220 : Tree 12 := .split 0 0x0 4 11 (66143816184664) box19941_11_gram221 box19941_11_gram230
private theorem box19941_11_gram220_checked : box19941_11_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram220_run box19941_11_gram220_left_eq box19941_11_gram220_right_eq box19941_11_gram221_checked box19941_11_gram230_checked

private def box19941_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram219_right.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_11_gram239_run0 : Option (Grid 12) := box19941_11_gram239_run0Rows.map Grid.ofRows
private theorem box19941_11_gram239_run0_eq : (box19941_11_gram219_right.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_11_gram239_run0 := by decide +kernel

private theorem box19941_11_gram239_run : box19941_11_gram219_right.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_11_gram239_run0 :=
  box19941_11_gram239_run0_eq

private def box19941_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram239_run0 0 0 1 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram239_left : Option (Grid 12) := box19941_11_gram239_leftRows.map Grid.ofRows
private theorem box19941_11_gram239_left_eq : splitChild? row19941Orientation.signs box19941_11_gram239_run0 0 0 1 11 (159384271114961) false = box19941_11_gram239_left := by decide +kernel

private def box19941_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram239_run0 0 0 1 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram239_right : Option (Grid 12) := box19941_11_gram239_rightRows.map Grid.ofRows
private theorem box19941_11_gram239_right_eq : splitChild? row19941Orientation.signs box19941_11_gram239_run0 0 0 1 11 (159384271114961) true = box19941_11_gram239_right := by decide +kernel

private def box19941_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram239_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_11_gram240_run0 : Option (Grid 12) := box19941_11_gram240_run0Rows.map Grid.ofRows
private theorem box19941_11_gram240_run0_eq : (box19941_11_gram239_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_11_gram240_run0 := by decide +kernel

private theorem box19941_11_gram240_run : box19941_11_gram239_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_11_gram240_run0 :=
  box19941_11_gram240_run0_eq

private def box19941_11_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram240_run0 0 0 4 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram240_left : Option (Grid 12) := box19941_11_gram240_leftRows.map Grid.ofRows
private theorem box19941_11_gram240_left_eq : splitChild? row19941Orientation.signs box19941_11_gram240_run0 0 0 4 11 (66143816184664) false = box19941_11_gram240_left := by decide +kernel

private def box19941_11_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram240_run0 0 0 4 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram240_right : Option (Grid 12) := box19941_11_gram240_rightRows.map Grid.ofRows
private theorem box19941_11_gram240_right_eq : splitChild? row19941Orientation.signs box19941_11_gram240_run0 0 0 4 11 (66143816184664) true = box19941_11_gram240_right := by decide +kernel

private def box19941_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram240_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516320b4a574a5a5b4a1b4b354a5b36052a3514351504175ba54ba43bab4a5b754a5b37541a341743143b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram241_run0 : Option (Grid 12) := box19941_11_gram241_run0Rows.map Grid.ofRows
private theorem box19941_11_gram241_run0_eq : (box19941_11_gram240_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516320b4a574a5a5b4a1b4b354a5b36052a3514351504175ba54ba43bab4a5b754a5b37541a341743143b5a5b4a1b454b1)) = box19941_11_gram241_run0 := by decide +kernel

private def box19941_11_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram241_run0.bind (run row19941Orientation.signs 3 0x32a6a6756375))).map Grid.toRows)
private def box19941_11_gram241_run32 : Option (Grid 12) := box19941_11_gram241_run32Rows.map Grid.ofRows
private theorem box19941_11_gram241_run32_eq : (box19941_11_gram241_run0.bind (run row19941Orientation.signs 3 0x32a6a6756375)) = box19941_11_gram241_run32 := by decide +kernel

private theorem box19941_11_gram241_run : box19941_11_gram240_left.bind (run row19941Orientation.signs 35 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516320b4a574a5a5b4a1b4b354a5b36052a3514351504175ba54ba43bab4a5b754a5b37541a341743143b5a5b4a1b454b1) = box19941_11_gram241_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516320b4a574a5a5b4a1b4b354a5b36052a3514351504175ba54ba43bab4a5b754a5b37541a341743143b5a5b4a1b454b1 box19941_11_gram241_run0_eq (box19941_11_gram241_run32_eq)

def box19941_11_gram241 : Tree 12 := .close 35 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516320b4a574a5a5b4a1b4b354a5b36052a3514351504175ba54ba43bab4a5b754a5b37541a341743143b5a5b4a1b454b1
private theorem box19941_11_gram241_checked : box19941_11_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram240_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram241_run (by decide +kernel)

private def box19941_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram240_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram242_run0 : Option (Grid 12) := box19941_11_gram242_run0Rows.map Grid.ofRows
private theorem box19941_11_gram242_run0_eq : (box19941_11_gram240_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_11_gram242_run0 := by decide +kernel

private theorem box19941_11_gram242_run : box19941_11_gram240_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_11_gram242_run0 :=
  box19941_11_gram242_run0_eq

private def box19941_11_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram242_run0 0 0 3 11 (-50270782724518) false).map Grid.toRows)
private def box19941_11_gram242_left : Option (Grid 12) := box19941_11_gram242_leftRows.map Grid.ofRows
private theorem box19941_11_gram242_left_eq : splitChild? row19941Orientation.signs box19941_11_gram242_run0 0 0 3 11 (-50270782724518) false = box19941_11_gram242_left := by decide +kernel

private def box19941_11_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram242_run0 0 0 3 11 (-50270782724518) true).map Grid.toRows)
private def box19941_11_gram242_right : Option (Grid 12) := box19941_11_gram242_rightRows.map Grid.ofRows
private theorem box19941_11_gram242_right_eq : splitChild? row19941Orientation.signs box19941_11_gram242_run0 0 0 3 11 (-50270782724518) true = box19941_11_gram242_right := by decide +kernel

private def box19941_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram242_left.bind (run row19941Orientation.signs 2 0xb721b253))).map Grid.toRows)
private def box19941_11_gram243_run0 : Option (Grid 12) := box19941_11_gram243_run0Rows.map Grid.ofRows
private theorem box19941_11_gram243_run0_eq : (box19941_11_gram242_left.bind (run row19941Orientation.signs 2 0xb721b253)) = box19941_11_gram243_run0 := by decide +kernel

private theorem box19941_11_gram243_run : box19941_11_gram242_left.bind (run row19941Orientation.signs 2 0xb721b253) = box19941_11_gram243_run0 :=
  box19941_11_gram243_run0_eq

private def box19941_11_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram243_run0 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram243_left : Option (Grid 12) := box19941_11_gram243_leftRows.map Grid.ofRows
private theorem box19941_11_gram243_left_eq : splitChild? row19941Orientation.signs box19941_11_gram243_run0 0 0 4 11 (89453929917238) false = box19941_11_gram243_left := by decide +kernel

private def box19941_11_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram243_run0 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram243_right : Option (Grid 12) := box19941_11_gram243_rightRows.map Grid.ofRows
private theorem box19941_11_gram243_right_eq : splitChild? row19941Orientation.signs box19941_11_gram243_run0 0 0 4 11 (89453929917238) true = box19941_11_gram243_right := by decide +kernel

private def box19941_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram243_left.bind (run row19941Orientation.signs 11 0x74a5a35175baa5b3a3417431403143ba43b5a5b4a1b4))).map Grid.toRows)
private def box19941_11_gram244_run0 : Option (Grid 12) := box19941_11_gram244_run0Rows.map Grid.ofRows
private theorem box19941_11_gram244_run0_eq : (box19941_11_gram243_left.bind (run row19941Orientation.signs 11 0x74a5a35175baa5b3a3417431403143ba43b5a5b4a1b4)) = box19941_11_gram244_run0 := by decide +kernel

private theorem box19941_11_gram244_run : box19941_11_gram243_left.bind (run row19941Orientation.signs 11 0x74a5a35175baa5b3a3417431403143ba43b5a5b4a1b4) = box19941_11_gram244_run0 :=
  box19941_11_gram244_run0_eq

private def box19941_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram244_run0 0 0 1 11 (136074157382387) false).map Grid.toRows)
private def box19941_11_gram244_left : Option (Grid 12) := box19941_11_gram244_leftRows.map Grid.ofRows
private theorem box19941_11_gram244_left_eq : splitChild? row19941Orientation.signs box19941_11_gram244_run0 0 0 1 11 (136074157382387) false = box19941_11_gram244_left := by decide +kernel

private def box19941_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram244_run0 0 0 1 11 (136074157382387) true).map Grid.toRows)
private def box19941_11_gram244_right : Option (Grid 12) := box19941_11_gram244_rightRows.map Grid.ofRows
private theorem box19941_11_gram244_right_eq : splitChild? row19941Orientation.signs box19941_11_gram244_run0 0 0 1 11 (136074157382387) true = box19941_11_gram244_right := by decide +kernel

private def box19941_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram244_left.bind (run row19941Orientation.signs 17 0x3062635260525021213065a775b4b754a65365326320321021b574a5a5b4a5b354b1))).map Grid.toRows)
private def box19941_11_gram245_run0 : Option (Grid 12) := box19941_11_gram245_run0Rows.map Grid.ofRows
private theorem box19941_11_gram245_run0_eq : (box19941_11_gram244_left.bind (run row19941Orientation.signs 17 0x3062635260525021213065a775b4b754a65365326320321021b574a5a5b4a5b354b1)) = box19941_11_gram245_run0 := by decide +kernel

private theorem box19941_11_gram245_run : box19941_11_gram244_left.bind (run row19941Orientation.signs 17 0x3062635260525021213065a775b4b754a65365326320321021b574a5a5b4a5b354b1) = box19941_11_gram245_run0 :=
  box19941_11_gram245_run0_eq

def box19941_11_gram245 : Tree 12 := .close 17 0x3062635260525021213065a775b4b754a65365326320321021b574a5a5b4a5b354b1
private theorem box19941_11_gram245_checked : box19941_11_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram244_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram245_run (by decide +kernel)

private def box19941_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram244_right.bind (run row19941Orientation.signs 28 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3a65360526532a351632074a5a5b475b4a1b450b4b754a5b3605254b150b1b051b041))).map Grid.toRows)
private def box19941_11_gram246_run0 : Option (Grid 12) := box19941_11_gram246_run0Rows.map Grid.ofRows
private theorem box19941_11_gram246_run0_eq : (box19941_11_gram244_right.bind (run row19941Orientation.signs 28 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3a65360526532a351632074a5a5b475b4a1b450b4b754a5b3605254b150b1b051b041)) = box19941_11_gram246_run0 := by decide +kernel

private theorem box19941_11_gram246_run : box19941_11_gram244_right.bind (run row19941Orientation.signs 28 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3a65360526532a351632074a5a5b475b4a1b450b4b754a5b3605254b150b1b051b041) = box19941_11_gram246_run0 :=
  box19941_11_gram246_run0_eq

def box19941_11_gram246 : Tree 12 := .close 28 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3a65360526532a351632074a5a5b475b4a1b450b4b754a5b3605254b150b1b051b041
private theorem box19941_11_gram246_checked : box19941_11_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram244_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram246_run (by decide +kernel)

def box19941_11_gram244 : Tree 12 := .split 11 0x74a5a35175baa5b3a3417431403143ba43b5a5b4a1b4 1 11 (136074157382387) box19941_11_gram245 box19941_11_gram246
private theorem box19941_11_gram244_checked : box19941_11_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram244_run box19941_11_gram244_left_eq box19941_11_gram244_right_eq box19941_11_gram245_checked box19941_11_gram246_checked

private def box19941_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram243_right.bind (run row19941Orientation.signs 3 0x435174baa5b4))).map Grid.toRows)
private def box19941_11_gram247_run0 : Option (Grid 12) := box19941_11_gram247_run0Rows.map Grid.ofRows
private theorem box19941_11_gram247_run0_eq : (box19941_11_gram243_right.bind (run row19941Orientation.signs 3 0x435174baa5b4)) = box19941_11_gram247_run0 := by decide +kernel

private theorem box19941_11_gram247_run : box19941_11_gram243_right.bind (run row19941Orientation.signs 3 0x435174baa5b4) = box19941_11_gram247_run0 :=
  box19941_11_gram247_run0_eq

private def box19941_11_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram247_run0 0 0 1 11 (136074157382387) false).map Grid.toRows)
private def box19941_11_gram247_left : Option (Grid 12) := box19941_11_gram247_leftRows.map Grid.ofRows
private theorem box19941_11_gram247_left_eq : splitChild? row19941Orientation.signs box19941_11_gram247_run0 0 0 1 11 (136074157382387) false = box19941_11_gram247_left := by decide +kernel

private def box19941_11_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram247_run0 0 0 1 11 (136074157382387) true).map Grid.toRows)
private def box19941_11_gram247_right : Option (Grid 12) := box19941_11_gram247_rightRows.map Grid.ofRows
private theorem box19941_11_gram247_right_eq : splitChild? row19941Orientation.signs box19941_11_gram247_run0 0 0 1 11 (136074157382387) true = box19941_11_gram247_right := by decide +kernel

private def box19941_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram247_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4a5b3a653653274baa37575b4a5b37541b7306320321074ba21b570b4b754a35454b1b051))).map Grid.toRows)
private def box19941_11_gram248_run0 : Option (Grid 12) := box19941_11_gram248_run0Rows.map Grid.ofRows
private theorem box19941_11_gram248_run0_eq : (box19941_11_gram247_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4a5b3a653653274baa37575b4a5b37541b7306320321074ba21b570b4b754a35454b1b051)) = box19941_11_gram248_run0 := by decide +kernel

private theorem box19941_11_gram248_run : box19941_11_gram247_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4a5b3a653653274baa37575b4a5b37541b7306320321074ba21b570b4b754a35454b1b051) = box19941_11_gram248_run0 :=
  box19941_11_gram248_run0_eq

def box19941_11_gram248 : Tree 12 := .close 22 0x5362635265a775b4a5b3a653653274baa37575b4a5b37541b7306320321074ba21b570b4b754a35454b1b051
private theorem box19941_11_gram248_checked : box19941_11_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram247_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram248_run (by decide +kernel)

private def box19941_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram247_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b4a5b3a65365326571b3416320612074baa37575b4b754a5b360525041403174ba43bab754a354435154b1))).map Grid.toRows)
private def box19941_11_gram249_run0 : Option (Grid 12) := box19941_11_gram249_run0Rows.map Grid.ofRows
private theorem box19941_11_gram249_run0_eq : (box19941_11_gram247_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b4a5b3a65365326571b3416320612074baa37575b4b754a5b360525041403174ba43bab754a354435154b1)) = box19941_11_gram249_run0 := by decide +kernel

private theorem box19941_11_gram249_run : box19941_11_gram247_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b4a5b3a65365326571b3416320612074baa37575b4b754a5b360525041403174ba43bab754a354435154b1) = box19941_11_gram249_run0 :=
  box19941_11_gram249_run0_eq

def box19941_11_gram249 : Tree 12 := .close 26 0x30626352605265a775b4a5b3a65365326571b3416320612074baa37575b4b754a5b360525041403174ba43bab754a354435154b1
private theorem box19941_11_gram249_checked : box19941_11_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram249_run (by decide +kernel)

def box19941_11_gram247 : Tree 12 := .split 3 0x435174baa5b4 1 11 (136074157382387) box19941_11_gram248 box19941_11_gram249
private theorem box19941_11_gram247_checked : box19941_11_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram243_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram247_run box19941_11_gram247_left_eq box19941_11_gram247_right_eq box19941_11_gram248_checked box19941_11_gram249_checked

def box19941_11_gram243 : Tree 12 := .split 2 0xb721b253 4 11 (89453929917238) box19941_11_gram244 box19941_11_gram247
private theorem box19941_11_gram243_checked : box19941_11_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram243_run box19941_11_gram243_left_eq box19941_11_gram243_right_eq box19941_11_gram244_checked box19941_11_gram247_checked

private def box19941_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram242_right.bind (run row19941Orientation.signs 26 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b0632043ba43b5a5b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_11_gram250_run0 : Option (Grid 12) := box19941_11_gram250_run0Rows.map Grid.ofRows
private theorem box19941_11_gram250_run0_eq : (box19941_11_gram242_right.bind (run row19941Orientation.signs 26 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b0632043ba43b5a5b3b683b083b253a34143b0)) = box19941_11_gram250_run0 := by decide +kernel

private theorem box19941_11_gram250_run : box19941_11_gram242_right.bind (run row19941Orientation.signs 26 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b0632043ba43b5a5b3b683b083b253a34143b0) = box19941_11_gram250_run0 :=
  box19941_11_gram250_run0_eq

def box19941_11_gram250 : Tree 12 := .close 26 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b0632043ba43b5a5b3b683b083b253a34143b0
private theorem box19941_11_gram250_checked : box19941_11_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram250_run (by decide +kernel)

def box19941_11_gram242 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-50270782724518) box19941_11_gram243 box19941_11_gram250
private theorem box19941_11_gram242_checked : box19941_11_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram240_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram242_run box19941_11_gram242_left_eq box19941_11_gram242_right_eq box19941_11_gram243_checked box19941_11_gram250_checked

def box19941_11_gram240 : Tree 12 := .split 1 0xb051 4 11 (66143816184664) box19941_11_gram241 box19941_11_gram242
private theorem box19941_11_gram240_checked : box19941_11_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram240_run box19941_11_gram240_left_eq box19941_11_gram240_right_eq box19941_11_gram241_checked box19941_11_gram242_checked

private def box19941_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram239_right.bind (run row19941Orientation.signs 10 0x63206120605250b4b081708181b354b1b451b051))).map Grid.toRows)
private def box19941_11_gram251_run0 : Option (Grid 12) := box19941_11_gram251_run0Rows.map Grid.ofRows
private theorem box19941_11_gram251_run0_eq : (box19941_11_gram239_right.bind (run row19941Orientation.signs 10 0x63206120605250b4b081708181b354b1b451b051)) = box19941_11_gram251_run0 := by decide +kernel

private theorem box19941_11_gram251_run : box19941_11_gram239_right.bind (run row19941Orientation.signs 10 0x63206120605250b4b081708181b354b1b451b051) = box19941_11_gram251_run0 :=
  box19941_11_gram251_run0_eq

private def box19941_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram251_run0 0 0 3 11 (-46748651848004) false).map Grid.toRows)
private def box19941_11_gram251_left : Option (Grid 12) := box19941_11_gram251_leftRows.map Grid.ofRows
private theorem box19941_11_gram251_left_eq : splitChild? row19941Orientation.signs box19941_11_gram251_run0 0 0 3 11 (-46748651848004) false = box19941_11_gram251_left := by decide +kernel

private def box19941_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram251_run0 0 0 3 11 (-46748651848004) true).map Grid.toRows)
private def box19941_11_gram251_right : Option (Grid 12) := box19941_11_gram251_rightRows.map Grid.ofRows
private theorem box19941_11_gram251_right_eq : splitChild? row19941Orientation.signs box19941_11_gram251_run0 0 0 3 11 (-46748651848004) true = box19941_11_gram251_right := by decide +kernel

private def box19941_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram251_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram252_run0 : Option (Grid 12) := box19941_11_gram252_run0Rows.map Grid.ofRows
private theorem box19941_11_gram252_run0_eq : (box19941_11_gram251_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram252_run0 := by decide +kernel

private theorem box19941_11_gram252_run : box19941_11_gram251_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram252_run0 :=
  box19941_11_gram252_run0_eq

def box19941_11_gram252 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram252_checked : box19941_11_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram252_run (by decide +kernel)

private def box19941_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram251_right.bind (run row19941Orientation.signs 14 0x206363b260b2b6826381b0818671821087b382b381b3b683b253b730))).map Grid.toRows)
private def box19941_11_gram253_run0 : Option (Grid 12) := box19941_11_gram253_run0Rows.map Grid.ofRows
private theorem box19941_11_gram253_run0_eq : (box19941_11_gram251_right.bind (run row19941Orientation.signs 14 0x206363b260b2b6826381b0818671821087b382b381b3b683b253b730)) = box19941_11_gram253_run0 := by decide +kernel

private theorem box19941_11_gram253_run : box19941_11_gram251_right.bind (run row19941Orientation.signs 14 0x206363b260b2b6826381b0818671821087b382b381b3b683b253b730) = box19941_11_gram253_run0 :=
  box19941_11_gram253_run0_eq

def box19941_11_gram253 : Tree 12 := .close 14 0x206363b260b2b6826381b0818671821087b382b381b3b683b253b730
private theorem box19941_11_gram253_checked : box19941_11_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram253_run (by decide +kernel)

def box19941_11_gram251 : Tree 12 := .split 10 0x63206120605250b4b081708181b354b1b451b051 3 11 (-46748651848004) box19941_11_gram252 box19941_11_gram253
private theorem box19941_11_gram251_checked : box19941_11_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram239_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram251_run box19941_11_gram251_left_eq box19941_11_gram251_right_eq box19941_11_gram252_checked box19941_11_gram253_checked

def box19941_11_gram239 : Tree 12 := .split 2 0xa2b5b253 1 11 (159384271114961) box19941_11_gram240 box19941_11_gram251
private theorem box19941_11_gram239_checked : box19941_11_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram239_run box19941_11_gram239_left_eq box19941_11_gram239_right_eq box19941_11_gram240_checked box19941_11_gram251_checked

def box19941_11_gram219 : Tree 12 := .split 0 0x0 3 11 (-81017976729520) box19941_11_gram220 box19941_11_gram239
private theorem box19941_11_gram219_checked : box19941_11_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram219_run box19941_11_gram219_left_eq box19941_11_gram219_right_eq box19941_11_gram220_checked box19941_11_gram239_checked

private theorem box19941_11_gram254_run : box19941_11_gram218_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram218_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram218_right

private def box19941_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_right 0 0 3 11 (-81017976729520) false).map Grid.toRows)
private def box19941_11_gram254_left : Option (Grid 12) := box19941_11_gram254_leftRows.map Grid.ofRows
private theorem box19941_11_gram254_left_eq : splitChild? row19941Orientation.signs box19941_11_gram218_right 0 0 3 11 (-81017976729520) false = box19941_11_gram254_left := by decide +kernel

private def box19941_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram218_right 0 0 3 11 (-81017976729520) true).map Grid.toRows)
private def box19941_11_gram254_right : Option (Grid 12) := box19941_11_gram254_rightRows.map Grid.ofRows
private theorem box19941_11_gram254_right_eq : splitChild? row19941Orientation.signs box19941_11_gram218_right 0 0 3 11 (-81017976729520) true = box19941_11_gram254_right := by decide +kernel

private def box19941_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram254_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_11_gram255_run0 : Option (Grid 12) := box19941_11_gram255_run0Rows.map Grid.ofRows
private theorem box19941_11_gram255_run0_eq : (box19941_11_gram254_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_11_gram255_run0 := by decide +kernel

private theorem box19941_11_gram255_run : box19941_11_gram254_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_11_gram255_run0 :=
  box19941_11_gram255_run0_eq

private def box19941_11_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram255_run0 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram255_left : Option (Grid 12) := box19941_11_gram255_leftRows.map Grid.ofRows
private theorem box19941_11_gram255_left_eq : splitChild? row19941Orientation.signs box19941_11_gram255_run0 0 0 4 11 (159384271114961) false = box19941_11_gram255_left := by decide +kernel

private def box19941_11_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram255_run0 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram255_right : Option (Grid 12) := box19941_11_gram255_rightRows.map Grid.ofRows
private theorem box19941_11_gram255_right_eq : splitChild? row19941Orientation.signs box19941_11_gram255_run0 0 0 4 11 (159384271114961) true = box19941_11_gram255_right := by decide +kernel

private def box19941_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram255_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_11_gram256_run0 : Option (Grid 12) := box19941_11_gram256_run0Rows.map Grid.ofRows
private theorem box19941_11_gram256_run0_eq : (box19941_11_gram255_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_11_gram256_run0 := by decide +kernel

private theorem box19941_11_gram256_run : box19941_11_gram255_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_11_gram256_run0 :=
  box19941_11_gram256_run0_eq

private def box19941_11_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram256_run0 0 0 1 11 (147627710820750) false).map Grid.toRows)
private def box19941_11_gram256_left : Option (Grid 12) := box19941_11_gram256_leftRows.map Grid.ofRows
private theorem box19941_11_gram256_left_eq : splitChild? row19941Orientation.signs box19941_11_gram256_run0 0 0 1 11 (147627710820750) false = box19941_11_gram256_left := by decide +kernel

private def box19941_11_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram256_run0 0 0 1 11 (147627710820750) true).map Grid.toRows)
private def box19941_11_gram256_right : Option (Grid 12) := box19941_11_gram256_rightRows.map Grid.ofRows
private theorem box19941_11_gram256_right_eq : splitChild? row19941Orientation.signs box19941_11_gram256_run0 0 0 1 11 (147627710820750) true = box19941_11_gram256_right := by decide +kernel

private def box19941_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram256_left.bind (run row19941Orientation.signs 32 0x91209210219691749074906292719761612061b960b9b6a7b7a4a6749074906264b1b6919081b6719271976190416194b974917474bab6a764a797b4b7a491a4a974a674a174b74174bab051b741))).map Grid.toRows)
private def box19941_11_gram257_run0 : Option (Grid 12) := box19941_11_gram257_run0Rows.map Grid.ofRows
private theorem box19941_11_gram257_run0_eq : (box19941_11_gram256_left.bind (run row19941Orientation.signs 32 0x91209210219691749074906292719761612061b960b9b6a7b7a4a6749074906264b1b6919081b6719271976190416194b974917474bab6a764a797b4b7a491a4a974a674a174b74174bab051b741)) = box19941_11_gram257_run0 := by decide +kernel

private def box19941_11_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram257_run0.bind (run row19941Orientation.signs 7 0x9120921021969174907490629271))).map Grid.toRows)
private def box19941_11_gram257_run32 : Option (Grid 12) := box19941_11_gram257_run32Rows.map Grid.ofRows
private theorem box19941_11_gram257_run32_eq : (box19941_11_gram257_run0.bind (run row19941Orientation.signs 7 0x9120921021969174907490629271)) = box19941_11_gram257_run32 := by decide +kernel

private theorem box19941_11_gram257_run : box19941_11_gram256_left.bind (run row19941Orientation.signs 39 0x91209210219691749074906292719761612061b960b9b6a7b7a4a6749074906264b1b6919081b6719271976190416194b974917474bab6a764a797b4b7a491a4a974a674a174b74174bab051b741) = box19941_11_gram257_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x91209210219691749074906292719761612061b960b9b6a7b7a4a6749074906264b1b6919081b6719271976190416194b974917474bab6a764a797b4b7a491a4a974a674a174b74174bab051b741 box19941_11_gram257_run0_eq (box19941_11_gram257_run32_eq)

def box19941_11_gram257 : Tree 12 := .close 39 0x91209210219691749074906292719761612061b960b9b6a7b7a4a6749074906264b1b6919081b6719271976190416194b974917474bab6a764a797b4b7a491a4a974a674a174b74174bab051b741
private theorem box19941_11_gram257_checked : box19941_11_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram256_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram257_run (by decide +kernel)

private def box19941_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram256_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram258_run0 : Option (Grid 12) := box19941_11_gram258_run0Rows.map Grid.ofRows
private theorem box19941_11_gram258_run0_eq : (box19941_11_gram256_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram258_run0 := by decide +kernel

private theorem box19941_11_gram258_run : box19941_11_gram256_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram258_run0 :=
  box19941_11_gram258_run0_eq

def box19941_11_gram258 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram258_checked : box19941_11_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram258_run (by decide +kernel)

def box19941_11_gram256 : Tree 12 := .split 1 0x74ba 1 11 (147627710820750) box19941_11_gram257 box19941_11_gram258
private theorem box19941_11_gram256_checked : box19941_11_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram255_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram256_run box19941_11_gram256_left_eq box19941_11_gram256_right_eq box19941_11_gram257_checked box19941_11_gram258_checked

private def box19941_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram255_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_11_gram259_run0 : Option (Grid 12) := box19941_11_gram259_run0Rows.map Grid.ofRows
private theorem box19941_11_gram259_run0_eq : (box19941_11_gram255_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0)) = box19941_11_gram259_run0 := by decide +kernel

private theorem box19941_11_gram259_run : box19941_11_gram255_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0) = box19941_11_gram259_run0 :=
  box19941_11_gram259_run0_eq

def box19941_11_gram259 : Tree 12 := .close 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0
private theorem box19941_11_gram259_checked : box19941_11_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram255_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram259_run (by decide +kernel)

def box19941_11_gram255 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (159384271114961) box19941_11_gram256 box19941_11_gram259
private theorem box19941_11_gram255_checked : box19941_11_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram255_run box19941_11_gram255_left_eq box19941_11_gram255_right_eq box19941_11_gram256_checked box19941_11_gram259_checked

private def box19941_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram254_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_11_gram260_run0 : Option (Grid 12) := box19941_11_gram260_run0Rows.map Grid.ofRows
private theorem box19941_11_gram260_run0_eq : (box19941_11_gram254_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_11_gram260_run0 := by decide +kernel

private theorem box19941_11_gram260_run : box19941_11_gram254_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_11_gram260_run0 :=
  box19941_11_gram260_run0_eq

private def box19941_11_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram260_run0 0 0 1 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram260_left : Option (Grid 12) := box19941_11_gram260_leftRows.map Grid.ofRows
private theorem box19941_11_gram260_left_eq : splitChild? row19941Orientation.signs box19941_11_gram260_run0 0 0 1 11 (159384271114961) false = box19941_11_gram260_left := by decide +kernel

private def box19941_11_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram260_run0 0 0 1 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram260_right : Option (Grid 12) := box19941_11_gram260_rightRows.map Grid.ofRows
private theorem box19941_11_gram260_right_eq : splitChild? row19941Orientation.signs box19941_11_gram260_run0 0 0 1 11 (159384271114961) true = box19941_11_gram260_right := by decide +kernel

private def box19941_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram260_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721))).map Grid.toRows)
private def box19941_11_gram261_run0 : Option (Grid 12) := box19941_11_gram261_run0Rows.map Grid.ofRows
private theorem box19941_11_gram261_run0_eq : (box19941_11_gram260_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721)) = box19941_11_gram261_run0 := by decide +kernel

private theorem box19941_11_gram261_run : box19941_11_gram260_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721) = box19941_11_gram261_run0 :=
  box19941_11_gram261_run0_eq

private def box19941_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram261_run0 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram261_left : Option (Grid 12) := box19941_11_gram261_leftRows.map Grid.ofRows
private theorem box19941_11_gram261_left_eq : splitChild? row19941Orientation.signs box19941_11_gram261_run0 0 0 4 11 (159384271114961) false = box19941_11_gram261_left := by decide +kernel

private def box19941_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram261_run0 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram261_right : Option (Grid 12) := box19941_11_gram261_rightRows.map Grid.ofRows
private theorem box19941_11_gram261_right_eq : splitChild? row19941Orientation.signs box19941_11_gram261_run0 0 0 4 11 (159384271114961) true = box19941_11_gram261_right := by decide +kernel

private def box19941_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram261_left.bind (run row19941Orientation.signs 32 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b290626152653263914391937192719041973193b8b6a764a76194b974a6749174978374ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab74174ba43baa1b4b741))).map Grid.toRows)
private def box19941_11_gram262_run0 : Option (Grid 12) := box19941_11_gram262_run0Rows.map Grid.ofRows
private theorem box19941_11_gram262_run0_eq : (box19941_11_gram261_left.bind (run row19941Orientation.signs 32 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b290626152653263914391937192719041973193b8b6a764a76194b974a6749174978374ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab74174ba43baa1b4b741)) = box19941_11_gram262_run0 := by decide +kernel

private def box19941_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram262_run0.bind (run row19941Orientation.signs 29 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b29062615265326391))).map Grid.toRows)
private def box19941_11_gram262_run32 : Option (Grid 12) := box19941_11_gram262_run32Rows.map Grid.ofRows
private theorem box19941_11_gram262_run32_eq : (box19941_11_gram262_run0.bind (run row19941Orientation.signs 29 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b29062615265326391)) = box19941_11_gram262_run32 := by decide +kernel

private theorem box19941_11_gram262_run : box19941_11_gram261_left.bind (run row19941Orientation.signs 61 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b290626152653263914391937192719041973193b8b6a764a76194b974a6749174978374ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab74174ba43baa1b4b741) = box19941_11_gram262_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b290626152653263914391937192719041973193b8b6a764a76194b974a6749174978374ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab74174ba43baa1b4b741 box19941_11_gram262_run0_eq (box19941_11_gram262_run32_eq)

def box19941_11_gram262 : Tree 12 := .close 61 0x63a5a375a365a6b3a5b3b3625362b63275326532a5b1639172919740213093103210219661947094a3749174907492b390b290626152653263914391937192719041973193b8b6a764a76194b974a6749174978374ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab74174ba43baa1b4b741
private theorem box19941_11_gram262_checked : box19941_11_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram261_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram262_run (by decide +kernel)

private def box19941_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram261_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783874174ba93b8b7a4b974b74174bab74174ba84b0))).map Grid.toRows)
private def box19941_11_gram263_run0 : Option (Grid 12) := box19941_11_gram263_run0Rows.map Grid.ofRows
private theorem box19941_11_gram263_run0_eq : (box19941_11_gram261_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783874174ba93b8b7a4b974b74174bab74174ba84b0)) = box19941_11_gram263_run0 := by decide +kernel

private theorem box19941_11_gram263_run : box19941_11_gram261_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783874174ba93b8b7a4b974b74174bab74174ba84b0) = box19941_11_gram263_run0 :=
  box19941_11_gram263_run0_eq

def box19941_11_gram263 : Tree 12 := .close 15 0x91b8b194b97491749783874174ba93b8b7a4b974b74174bab74174ba84b0
private theorem box19941_11_gram263_checked : box19941_11_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram263_run (by decide +kernel)

def box19941_11_gram261 : Tree 12 := .split 4 0x81b074bab051b721 4 11 (159384271114961) box19941_11_gram262 box19941_11_gram263
private theorem box19941_11_gram261_checked : box19941_11_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram261_run box19941_11_gram261_left_eq box19941_11_gram261_right_eq box19941_11_gram262_checked box19941_11_gram263_checked

private def box19941_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram260_right.bind (run row19941Orientation.signs 12 0xb081b73081b2b0817081821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_11_gram264_run0 : Option (Grid 12) := box19941_11_gram264_run0Rows.map Grid.ofRows
private theorem box19941_11_gram264_run0_eq : (box19941_11_gram260_right.bind (run row19941Orientation.signs 12 0xb081b73081b2b0817081821082b381b3b253b351b051b731)) = box19941_11_gram264_run0 := by decide +kernel

private theorem box19941_11_gram264_run : box19941_11_gram260_right.bind (run row19941Orientation.signs 12 0xb081b73081b2b0817081821082b381b3b253b351b051b731) = box19941_11_gram264_run0 :=
  box19941_11_gram264_run0_eq

private def box19941_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram264_run0 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram264_left : Option (Grid 12) := box19941_11_gram264_leftRows.map Grid.ofRows
private theorem box19941_11_gram264_left_eq : splitChild? row19941Orientation.signs box19941_11_gram264_run0 0 0 4 11 (159384271114961) false = box19941_11_gram264_left := by decide +kernel

private def box19941_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram264_run0 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram264_right : Option (Grid 12) := box19941_11_gram264_rightRows.map Grid.ofRows
private theorem box19941_11_gram264_right_eq : splitChild? row19941Orientation.signs box19941_11_gram264_run0 0 0 4 11 (159384271114961) true = box19941_11_gram264_right := by decide +kernel

private def box19941_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram264_left.bind (run row19941Orientation.signs 10 0xa5b3a3b7b730708181b2b253b3414351a5b454b1))).map Grid.toRows)
private def box19941_11_gram265_run0 : Option (Grid 12) := box19941_11_gram265_run0Rows.map Grid.ofRows
private theorem box19941_11_gram265_run0_eq : (box19941_11_gram264_left.bind (run row19941Orientation.signs 10 0xa5b3a3b7b730708181b2b253b3414351a5b454b1)) = box19941_11_gram265_run0 := by decide +kernel

private theorem box19941_11_gram265_run : box19941_11_gram264_left.bind (run row19941Orientation.signs 10 0xa5b3a3b7b730708181b2b253b3414351a5b454b1) = box19941_11_gram265_run0 :=
  box19941_11_gram265_run0_eq

private def box19941_11_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram265_run0 0 0 1 11 (182694384847535) false).map Grid.toRows)
private def box19941_11_gram265_left : Option (Grid 12) := box19941_11_gram265_leftRows.map Grid.ofRows
private theorem box19941_11_gram265_left_eq : splitChild? row19941Orientation.signs box19941_11_gram265_run0 0 0 1 11 (182694384847535) false = box19941_11_gram265_left := by decide +kernel

private def box19941_11_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram265_run0 0 0 1 11 (182694384847535) true).map Grid.toRows)
private def box19941_11_gram265_right : Option (Grid 12) := box19941_11_gram265_rightRows.map Grid.ofRows
private theorem box19941_11_gram265_right_eq : splitChild? row19941Orientation.signs box19941_11_gram265_run0 0 0 1 11 (182694384847535) true = box19941_11_gram265_right := by decide +kernel

private def box19941_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram265_left.bind (run row19941Orientation.signs 22 0xb632b34163b8b6a7a653b253b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051))).map Grid.toRows)
private def box19941_11_gram266_run0 : Option (Grid 12) := box19941_11_gram266_run0Rows.map Grid.ofRows
private theorem box19941_11_gram266_run0_eq : (box19941_11_gram265_left.bind (run row19941Orientation.signs 22 0xb632b34163b8b6a7a653b253b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051)) = box19941_11_gram266_run0 := by decide +kernel

private theorem box19941_11_gram266_run : box19941_11_gram265_left.bind (run row19941Orientation.signs 22 0xb632b34163b8b6a7a653b253b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051) = box19941_11_gram266_run0 :=
  box19941_11_gram266_run0_eq

def box19941_11_gram266 : Tree 12 := .close 22 0xb632b34163b8b6a7a653b253b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051
private theorem box19941_11_gram266_checked : box19941_11_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram265_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram266_run (by decide +kernel)

private def box19941_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram265_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram267_run0 : Option (Grid 12) := box19941_11_gram267_run0Rows.map Grid.ofRows
private theorem box19941_11_gram267_run0_eq : (box19941_11_gram265_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram267_run0 := by decide +kernel

private theorem box19941_11_gram267_run : box19941_11_gram265_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram267_run0 :=
  box19941_11_gram267_run0_eq

def box19941_11_gram267 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram267_checked : box19941_11_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram265_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram267_run (by decide +kernel)

def box19941_11_gram265 : Tree 12 := .split 10 0xa5b3a3b7b730708181b2b253b3414351a5b454b1 1 11 (182694384847535) box19941_11_gram266 box19941_11_gram267
private theorem box19941_11_gram265_checked : box19941_11_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram264_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram265_run box19941_11_gram265_left_eq box19941_11_gram265_right_eq box19941_11_gram266_checked box19941_11_gram267_checked

private def box19941_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram264_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0))).map Grid.toRows)
private def box19941_11_gram268_run0 : Option (Grid 12) := box19941_11_gram268_run0Rows.map Grid.ofRows
private theorem box19941_11_gram268_run0_eq : (box19941_11_gram264_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0)) = box19941_11_gram268_run0 := by decide +kernel

private theorem box19941_11_gram268_run : box19941_11_gram264_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0) = box19941_11_gram268_run0 :=
  box19941_11_gram268_run0_eq

def box19941_11_gram268 : Tree 12 := .close 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0
private theorem box19941_11_gram268_checked : box19941_11_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram268_run (by decide +kernel)

def box19941_11_gram264 : Tree 12 := .split 12 0xb081b73081b2b0817081821082b381b3b253b351b051b731 4 11 (159384271114961) box19941_11_gram265 box19941_11_gram268
private theorem box19941_11_gram264_checked : box19941_11_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram260_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram264_run box19941_11_gram264_left_eq box19941_11_gram264_right_eq box19941_11_gram265_checked box19941_11_gram268_checked

def box19941_11_gram260 : Tree 12 := .split 2 0xb083b253 1 11 (159384271114961) box19941_11_gram261 box19941_11_gram264
private theorem box19941_11_gram260_checked : box19941_11_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram254_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram260_run box19941_11_gram260_left_eq box19941_11_gram260_right_eq box19941_11_gram261_checked box19941_11_gram264_checked

def box19941_11_gram254 : Tree 12 := .split 0 0x0 3 11 (-81017976729520) box19941_11_gram255 box19941_11_gram260
private theorem box19941_11_gram254_checked : box19941_11_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram254_run box19941_11_gram254_left_eq box19941_11_gram254_right_eq box19941_11_gram255_checked box19941_11_gram260_checked

def box19941_11_gram218 : Tree 12 := .split 10 0x75326571823061207253615360526032b3515021 4 11 (112764043649813) box19941_11_gram219 box19941_11_gram254
theorem box19941_11_gram218_checked : box19941_11_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram218_run box19941_11_gram218_left_eq box19941_11_gram218_right_eq box19941_11_gram219_checked box19941_11_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

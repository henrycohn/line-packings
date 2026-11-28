module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17501_6_start : Option (Grid 12) := box17501_6_startRows.map Grid.ofRows
private theorem box17501_6_start_eq : (some (angleStart row17501Pattern row17501Cuts (206004498580110, 206373934487043))) = box17501_6_start := by decide +kernel

private def box17501_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_start.bind (run row17501Orientation.signs 5 0x4031b28797a542657382))).map Grid.toRows)
private def box17501_6_gram0_run0 : Option (Grid 12) := box17501_6_gram0_run0Rows.map Grid.ofRows
private theorem box17501_6_gram0_run0_eq : (box17501_6_start.bind (run row17501Orientation.signs 5 0x4031b28797a542657382)) = box17501_6_gram0_run0 := by decide +kernel

private theorem box17501_6_gram0_run : box17501_6_start.bind (run row17501Orientation.signs 5 0x4031b28797a542657382) = box17501_6_gram0_run0 :=
  box17501_6_gram0_run0_eq

private def box17501_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram0_run0 0 0 3 6 (-113219021286511) false).map Grid.toRows)
private def box17501_6_gram0_left : Option (Grid 12) := box17501_6_gram0_leftRows.map Grid.ofRows
private theorem box17501_6_gram0_left_eq : splitChild? row17501Orientation.signs box17501_6_gram0_run0 0 0 3 6 (-113219021286511) false = box17501_6_gram0_left := by decide +kernel

private def box17501_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram0_run0 0 0 3 6 (-113219021286511) true).map Grid.toRows)
private def box17501_6_gram0_right : Option (Grid 12) := box17501_6_gram0_rightRows.map Grid.ofRows
private theorem box17501_6_gram0_right_eq : splitChild? row17501Orientation.signs box17501_6_gram0_run0 0 0 3 6 (-113219021286511) true = box17501_6_gram0_right := by decide +kernel

private def box17501_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_6_gram1_run0 : Option (Grid 12) := box17501_6_gram1_run0Rows.map Grid.ofRows
private theorem box17501_6_gram1_run0_eq : (box17501_6_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_6_gram1_run0 := by decide +kernel

private theorem box17501_6_gram1_run : box17501_6_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_6_gram1_run0 :=
  box17501_6_gram1_run0_eq

private def box17501_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram1_run0 0 0 2 3 (77997531248709) false).map Grid.toRows)
private def box17501_6_gram1_left : Option (Grid 12) := box17501_6_gram1_leftRows.map Grid.ofRows
private theorem box17501_6_gram1_left_eq : splitChild? row17501Orientation.signs box17501_6_gram1_run0 0 0 2 3 (77997531248709) false = box17501_6_gram1_left := by decide +kernel

private def box17501_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram1_run0 0 0 2 3 (77997531248709) true).map Grid.toRows)
private def box17501_6_gram1_right : Option (Grid 12) := box17501_6_gram1_rightRows.map Grid.ofRows
private theorem box17501_6_gram1_right_eq : splitChild? row17501Orientation.signs box17501_6_gram1_run0 0 0 2 3 (77997531248709) true = box17501_6_gram1_right := by decide +kernel

private theorem box17501_6_gram2_run : box17501_6_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_6_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_6_gram1_left

private def box17501_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram1_left 0 0 3 6 (-159796477886777) false).map Grid.toRows)
private def box17501_6_gram2_left : Option (Grid 12) := box17501_6_gram2_leftRows.map Grid.ofRows
private theorem box17501_6_gram2_left_eq : splitChild? row17501Orientation.signs box17501_6_gram1_left 0 0 3 6 (-159796477886777) false = box17501_6_gram2_left := by decide +kernel

private def box17501_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram1_left 0 0 3 6 (-159796477886777) true).map Grid.toRows)
private def box17501_6_gram2_right : Option (Grid 12) := box17501_6_gram2_rightRows.map Grid.ofRows
private theorem box17501_6_gram2_right_eq : splitChild? row17501Orientation.signs box17501_6_gram1_left 0 0 3 6 (-159796477886777) true = box17501_6_gram2_right := by decide +kernel

private def box17501_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram2_left.bind (run row17501Orientation.signs 1 0x9863))).map Grid.toRows)
private def box17501_6_gram3_run0 : Option (Grid 12) := box17501_6_gram3_run0Rows.map Grid.ofRows
private theorem box17501_6_gram3_run0_eq : (box17501_6_gram2_left.bind (run row17501Orientation.signs 1 0x9863)) = box17501_6_gram3_run0 := by decide +kernel

private theorem box17501_6_gram3_run : box17501_6_gram2_left.bind (run row17501Orientation.signs 1 0x9863) = box17501_6_gram3_run0 :=
  box17501_6_gram3_run0_eq

private def box17501_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram3_run0 0 0 2 3 (47212717115687) false).map Grid.toRows)
private def box17501_6_gram3_left : Option (Grid 12) := box17501_6_gram3_leftRows.map Grid.ofRows
private theorem box17501_6_gram3_left_eq : splitChild? row17501Orientation.signs box17501_6_gram3_run0 0 0 2 3 (47212717115687) false = box17501_6_gram3_left := by decide +kernel

private def box17501_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram3_run0 0 0 2 3 (47212717115687) true).map Grid.toRows)
private def box17501_6_gram3_right : Option (Grid 12) := box17501_6_gram3_rightRows.map Grid.ofRows
private theorem box17501_6_gram3_right_eq : splitChild? row17501Orientation.signs box17501_6_gram3_run0 0 0 2 3 (47212717115687) true = box17501_6_gram3_right := by decide +kernel

private def box17501_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130))).map Grid.toRows)
private def box17501_6_gram4_run0 : Option (Grid 12) := box17501_6_gram4_run0Rows.map Grid.ofRows
private theorem box17501_6_gram4_run0_eq : (box17501_6_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130)) = box17501_6_gram4_run0 := by decide +kernel

private theorem box17501_6_gram4_run : box17501_6_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130) = box17501_6_gram4_run0 :=
  box17501_6_gram4_run0_eq

private def box17501_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram4_run0 0 0 3 6 (-183085206186910) false).map Grid.toRows)
private def box17501_6_gram4_left : Option (Grid 12) := box17501_6_gram4_leftRows.map Grid.ofRows
private theorem box17501_6_gram4_left_eq : splitChild? row17501Orientation.signs box17501_6_gram4_run0 0 0 3 6 (-183085206186910) false = box17501_6_gram4_left := by decide +kernel

private def box17501_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram4_run0 0 0 3 6 (-183085206186910) true).map Grid.toRows)
private def box17501_6_gram4_right : Option (Grid 12) := box17501_6_gram4_rightRows.map Grid.ofRows
private theorem box17501_6_gram4_right_eq : splitChild? row17501Orientation.signs box17501_6_gram4_run0 0 0 3 6 (-183085206186910) true = box17501_6_gram4_right := by decide +kernel

private def box17501_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_6_gram5_run0 : Option (Grid 12) := box17501_6_gram5_run0Rows.map Grid.ofRows
private theorem box17501_6_gram5_run0_eq : (box17501_6_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_6_gram5_run0 := by decide +kernel

private theorem box17501_6_gram5_run : box17501_6_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_6_gram5_run0 :=
  box17501_6_gram5_run0_eq

def box17501_6_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_6_gram5_checked : box17501_6_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_6_gram5_run (by decide +kernel)

private def box17501_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram4_right.bind (run row17501Orientation.signs 15 0x7395426564b1913043b653866193b6819180859661938093928390839863))).map Grid.toRows)
private def box17501_6_gram6_run0 : Option (Grid 12) := box17501_6_gram6_run0Rows.map Grid.ofRows
private theorem box17501_6_gram6_run0_eq : (box17501_6_gram4_right.bind (run row17501Orientation.signs 15 0x7395426564b1913043b653866193b6819180859661938093928390839863)) = box17501_6_gram6_run0 := by decide +kernel

private theorem box17501_6_gram6_run : box17501_6_gram4_right.bind (run row17501Orientation.signs 15 0x7395426564b1913043b653866193b6819180859661938093928390839863) = box17501_6_gram6_run0 :=
  box17501_6_gram6_run0_eq

private def box17501_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram6_run0 0 0 2 3 (33638412600832) false).map Grid.toRows)
private def box17501_6_gram6_left : Option (Grid 12) := box17501_6_gram6_leftRows.map Grid.ofRows
private theorem box17501_6_gram6_left_eq : splitChild? row17501Orientation.signs box17501_6_gram6_run0 0 0 2 3 (33638412600832) false = box17501_6_gram6_left := by decide +kernel

private def box17501_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram6_run0 0 0 2 3 (33638412600832) true).map Grid.toRows)
private def box17501_6_gram6_right : Option (Grid 12) := box17501_6_gram6_rightRows.map Grid.ofRows
private theorem box17501_6_gram6_right_eq : splitChild? row17501Orientation.signs box17501_6_gram6_run0 0 0 2 3 (33638412600832) true = box17501_6_gram6_right := by decide +kernel

private def box17501_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram6_left.bind (run row17501Orientation.signs 23 0xa273a243738287b14253718287b14321425387b2b281432171205386a39542535362853281327132703243212130))).map Grid.toRows)
private def box17501_6_gram7_run0 : Option (Grid 12) := box17501_6_gram7_run0Rows.map Grid.ofRows
private theorem box17501_6_gram7_run0_eq : (box17501_6_gram6_left.bind (run row17501Orientation.signs 23 0xa273a243738287b14253718287b14321425387b2b281432171205386a39542535362853281327132703243212130)) = box17501_6_gram7_run0 := by decide +kernel

private theorem box17501_6_gram7_run : box17501_6_gram6_left.bind (run row17501Orientation.signs 23 0xa273a243738287b14253718287b14321425387b2b281432171205386a39542535362853281327132703243212130) = box17501_6_gram7_run0 :=
  box17501_6_gram7_run0_eq

def box17501_6_gram7 : Tree 12 := .close 23 0xa273a243738287b14253718287b14321425387b2b281432171205386a39542535362853281327132703243212130
private theorem box17501_6_gram7_checked : box17501_6_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_6_gram7_run (by decide +kernel)

private def box17501_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram6_right.bind (run row17501Orientation.signs 8 0x82b7829692638792b281923182302130))).map Grid.toRows)
private def box17501_6_gram8_run0 : Option (Grid 12) := box17501_6_gram8_run0Rows.map Grid.ofRows
private theorem box17501_6_gram8_run0_eq : (box17501_6_gram6_right.bind (run row17501Orientation.signs 8 0x82b7829692638792b281923182302130)) = box17501_6_gram8_run0 := by decide +kernel

private theorem box17501_6_gram8_run : box17501_6_gram6_right.bind (run row17501Orientation.signs 8 0x82b7829692638792b281923182302130) = box17501_6_gram8_run0 :=
  box17501_6_gram8_run0_eq

def box17501_6_gram8 : Tree 12 := .close 8 0x82b7829692638792b281923182302130
private theorem box17501_6_gram8_checked : box17501_6_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram8_run (by decide +kernel)

def box17501_6_gram6 : Tree 12 := .split 15 0x7395426564b1913043b653866193b6819180859661938093928390839863 2 3 (33638412600832) box17501_6_gram7 box17501_6_gram8
private theorem box17501_6_gram6_checked : box17501_6_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_6_gram6_run box17501_6_gram6_left_eq box17501_6_gram6_right_eq box17501_6_gram7_checked box17501_6_gram8_checked

def box17501_6_gram4 : Tree 12 := .split 6 0x918053628132613280322130 3 6 (-183085206186910) box17501_6_gram5 box17501_6_gram6
private theorem box17501_6_gram4_checked : box17501_6_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram4_run box17501_6_gram4_left_eq box17501_6_gram4_right_eq box17501_6_gram5_checked box17501_6_gram6_checked

private def box17501_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_6_gram9_run0 : Option (Grid 12) := box17501_6_gram9_run0Rows.map Grid.ofRows
private theorem box17501_6_gram9_run0_eq : (box17501_6_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_6_gram9_run0 := by decide +kernel

private theorem box17501_6_gram9_run : box17501_6_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_6_gram9_run0 :=
  box17501_6_gram9_run0_eq

def box17501_6_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_6_gram9_checked : box17501_6_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram9_run (by decide +kernel)

def box17501_6_gram3 : Tree 12 := .split 1 0x9863 2 3 (47212717115687) box17501_6_gram4 box17501_6_gram9
private theorem box17501_6_gram3_checked : box17501_6_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram3_run box17501_6_gram3_left_eq box17501_6_gram3_right_eq box17501_6_gram4_checked box17501_6_gram9_checked

private theorem box17501_6_gram10_run : box17501_6_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_6_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_6_gram2_right

private def box17501_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram2_right 0 0 2 3 (49030819667343) false).map Grid.toRows)
private def box17501_6_gram10_left : Option (Grid 12) := box17501_6_gram10_leftRows.map Grid.ofRows
private theorem box17501_6_gram10_left_eq : splitChild? row17501Orientation.signs box17501_6_gram2_right 0 0 2 3 (49030819667343) false = box17501_6_gram10_left := by decide +kernel

private def box17501_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram2_right 0 0 2 3 (49030819667343) true).map Grid.toRows)
private def box17501_6_gram10_right : Option (Grid 12) := box17501_6_gram10_rightRows.map Grid.ofRows
private theorem box17501_6_gram10_right_eq : splitChild? row17501Orientation.signs box17501_6_gram2_right 0 0 2 3 (49030819667343) true = box17501_6_gram10_right := by decide +kernel

private def box17501_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram10_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_6_gram11_run0 : Option (Grid 12) := box17501_6_gram11_run0Rows.map Grid.ofRows
private theorem box17501_6_gram11_run0_eq : (box17501_6_gram10_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_6_gram11_run0 := by decide +kernel

private theorem box17501_6_gram11_run : box17501_6_gram10_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_6_gram11_run0 :=
  box17501_6_gram11_run0_eq

private def box17501_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram11_run0 0 0 3 6 (-136507749586644) false).map Grid.toRows)
private def box17501_6_gram11_left : Option (Grid 12) := box17501_6_gram11_leftRows.map Grid.ofRows
private theorem box17501_6_gram11_left_eq : splitChild? row17501Orientation.signs box17501_6_gram11_run0 0 0 3 6 (-136507749586644) false = box17501_6_gram11_left := by decide +kernel

private def box17501_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram11_run0 0 0 3 6 (-136507749586644) true).map Grid.toRows)
private def box17501_6_gram11_right : Option (Grid 12) := box17501_6_gram11_rightRows.map Grid.ofRows
private theorem box17501_6_gram11_right_eq : splitChild? row17501Orientation.signs box17501_6_gram11_run0 0 0 3 6 (-136507749586644) true = box17501_6_gram11_right := by decide +kernel

private def box17501_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362))).map Grid.toRows)
private def box17501_6_gram12_run0 : Option (Grid 12) := box17501_6_gram12_run0Rows.map Grid.ofRows
private theorem box17501_6_gram12_run0_eq : (box17501_6_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362)) = box17501_6_gram12_run0 := by decide +kernel

private theorem box17501_6_gram12_run : box17501_6_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362) = box17501_6_gram12_run0 :=
  box17501_6_gram12_run0_eq

private def box17501_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram12_run0 0 0 2 3 (34547463876660) false).map Grid.toRows)
private def box17501_6_gram12_left : Option (Grid 12) := box17501_6_gram12_leftRows.map Grid.ofRows
private theorem box17501_6_gram12_left_eq : splitChild? row17501Orientation.signs box17501_6_gram12_run0 0 0 2 3 (34547463876660) false = box17501_6_gram12_left := by decide +kernel

private def box17501_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram12_run0 0 0 2 3 (34547463876660) true).map Grid.toRows)
private def box17501_6_gram12_right : Option (Grid 12) := box17501_6_gram12_rightRows.map Grid.ofRows
private theorem box17501_6_gram12_right_eq : splitChild? row17501Orientation.signs box17501_6_gram12_run0 0 0 2 3 (34547463876660) true = box17501_6_gram12_right := by decide +kernel

private def box17501_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram12_left.bind (run row17501Orientation.signs 28 0x98737382873287b173a997a5a3759783738271828732753287b17382718287b187b27120b28787b271327032b281a3957395536281322130))).map Grid.toRows)
private def box17501_6_gram13_run0 : Option (Grid 12) := box17501_6_gram13_run0Rows.map Grid.ofRows
private theorem box17501_6_gram13_run0_eq : (box17501_6_gram12_left.bind (run row17501Orientation.signs 28 0x98737382873287b173a997a5a3759783738271828732753287b17382718287b187b27120b28787b271327032b281a3957395536281322130)) = box17501_6_gram13_run0 := by decide +kernel

private theorem box17501_6_gram13_run : box17501_6_gram12_left.bind (run row17501Orientation.signs 28 0x98737382873287b173a997a5a3759783738271828732753287b17382718287b187b27120b28787b271327032b281a3957395536281322130) = box17501_6_gram13_run0 :=
  box17501_6_gram13_run0_eq

def box17501_6_gram13 : Tree 12 := .close 28 0x98737382873287b173a997a5a3759783738271828732753287b17382718287b187b27120b28787b271327032b281a3957395536281322130
private theorem box17501_6_gram13_checked : box17501_6_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_6_gram13_run (by decide +kernel)

private def box17501_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram12_right.bind (run row17501Orientation.signs 26 0xb287b29687b28792b972976276b1b681b281826192317120b287709581936193b9839283916387b2918271326132b281b3212130))).map Grid.toRows)
private def box17501_6_gram14_run0 : Option (Grid 12) := box17501_6_gram14_run0Rows.map Grid.ofRows
private theorem box17501_6_gram14_run0_eq : (box17501_6_gram12_right.bind (run row17501Orientation.signs 26 0xb287b29687b28792b972976276b1b681b281826192317120b287709581936193b9839283916387b2918271326132b281b3212130)) = box17501_6_gram14_run0 := by decide +kernel

private theorem box17501_6_gram14_run : box17501_6_gram12_right.bind (run row17501Orientation.signs 26 0xb287b29687b28792b972976276b1b681b281826192317120b287709581936193b9839283916387b2918271326132b281b3212130) = box17501_6_gram14_run0 :=
  box17501_6_gram14_run0_eq

def box17501_6_gram14 : Tree 12 := .close 26 0xb287b29687b28792b972976276b1b681b281826192317120b287709581936193b9839283916387b2918271326132b281b3212130
private theorem box17501_6_gram14_checked : box17501_6_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram14_run (by decide +kernel)

def box17501_6_gram12 : Tree 12 := .split 7 0x7395538661938596928398635362 2 3 (34547463876660) box17501_6_gram13 box17501_6_gram14
private theorem box17501_6_gram12_checked : box17501_6_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram12_run box17501_6_gram12_left_eq box17501_6_gram12_right_eq box17501_6_gram13_checked box17501_6_gram14_checked

private def box17501_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram11_right.bind (run row17501Orientation.signs 14 0x51627396619376929180813280328296538692638596809692839863))).map Grid.toRows)
private def box17501_6_gram15_run0 : Option (Grid 12) := box17501_6_gram15_run0Rows.map Grid.ofRows
private theorem box17501_6_gram15_run0_eq : (box17501_6_gram11_right.bind (run row17501Orientation.signs 14 0x51627396619376929180813280328296538692638596809692839863)) = box17501_6_gram15_run0 := by decide +kernel

private theorem box17501_6_gram15_run : box17501_6_gram11_right.bind (run row17501Orientation.signs 14 0x51627396619376929180813280328296538692638596809692839863) = box17501_6_gram15_run0 :=
  box17501_6_gram15_run0_eq

private def box17501_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram15_run0 0 0 2 3 (34547463876660) false).map Grid.toRows)
private def box17501_6_gram15_left : Option (Grid 12) := box17501_6_gram15_leftRows.map Grid.ofRows
private theorem box17501_6_gram15_left_eq : splitChild? row17501Orientation.signs box17501_6_gram15_run0 0 0 2 3 (34547463876660) false = box17501_6_gram15_left := by decide +kernel

private def box17501_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram15_run0 0 0 2 3 (34547463876660) true).map Grid.toRows)
private def box17501_6_gram15_right : Option (Grid 12) := box17501_6_gram15_rightRows.map Grid.ofRows
private theorem box17501_6_gram15_right_eq : splitChild? row17501Orientation.signs box17501_6_gram15_run0 0 0 2 3 (34547463876660) true = box17501_6_gram15_right := by decide +kernel

private def box17501_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram15_left.bind (run row17501Orientation.signs 23 0x625353a2a352a2b7ba95b983b382b972b372b532b281b2878296a39573959283926387b253628132b28121307320))).map Grid.toRows)
private def box17501_6_gram16_run0 : Option (Grid 12) := box17501_6_gram16_run0Rows.map Grid.ofRows
private theorem box17501_6_gram16_run0_eq : (box17501_6_gram15_left.bind (run row17501Orientation.signs 23 0x625353a2a352a2b7ba95b983b382b972b372b532b281b2878296a39573959283926387b253628132b28121307320)) = box17501_6_gram16_run0 := by decide +kernel

private theorem box17501_6_gram16_run : box17501_6_gram15_left.bind (run row17501Orientation.signs 23 0x625353a2a352a2b7ba95b983b382b972b372b532b281b2878296a39573959283926387b253628132b28121307320) = box17501_6_gram16_run0 :=
  box17501_6_gram16_run0_eq

def box17501_6_gram16 : Tree 12 := .close 23 0x625353a2a352a2b7ba95b983b382b972b372b532b281b2878296a39573959283926387b253628132b28121307320
private theorem box17501_6_gram16_checked : box17501_6_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_6_gram16_run (by decide +kernel)

private def box17501_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram15_right.bind (run row17501Orientation.signs 25 0x32b7b3967395b983b3827382b9725362b681b2818261532153206120b28761939283926387b2918251628132b28150212130))).map Grid.toRows)
private def box17501_6_gram17_run0 : Option (Grid 12) := box17501_6_gram17_run0Rows.map Grid.ofRows
private theorem box17501_6_gram17_run0_eq : (box17501_6_gram15_right.bind (run row17501Orientation.signs 25 0x32b7b3967395b983b3827382b9725362b681b2818261532153206120b28761939283926387b2918251628132b28150212130)) = box17501_6_gram17_run0 := by decide +kernel

private theorem box17501_6_gram17_run : box17501_6_gram15_right.bind (run row17501Orientation.signs 25 0x32b7b3967395b983b3827382b9725362b681b2818261532153206120b28761939283926387b2918251628132b28150212130) = box17501_6_gram17_run0 :=
  box17501_6_gram17_run0_eq

def box17501_6_gram17 : Tree 12 := .close 25 0x32b7b3967395b983b3827382b9725362b681b2818261532153206120b28761939283926387b2918251628132b28150212130
private theorem box17501_6_gram17_checked : box17501_6_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram17_run (by decide +kernel)

def box17501_6_gram15 : Tree 12 := .split 14 0x51627396619376929180813280328296538692638596809692839863 2 3 (34547463876660) box17501_6_gram16 box17501_6_gram17
private theorem box17501_6_gram15_checked : box17501_6_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_6_gram15_run box17501_6_gram15_left_eq box17501_6_gram15_right_eq box17501_6_gram16_checked box17501_6_gram17_checked

def box17501_6_gram11 : Tree 12 := .split 1 0x2130 3 6 (-136507749586644) box17501_6_gram12 box17501_6_gram15
private theorem box17501_6_gram11_checked : box17501_6_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram11_run box17501_6_gram11_left_eq box17501_6_gram11_right_eq box17501_6_gram12_checked box17501_6_gram15_checked

private def box17501_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_6_gram18_run0 : Option (Grid 12) := box17501_6_gram18_run0Rows.map Grid.ofRows
private theorem box17501_6_gram18_run0_eq : (box17501_6_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_6_gram18_run0 := by decide +kernel

private theorem box17501_6_gram18_run : box17501_6_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_6_gram18_run0 :=
  box17501_6_gram18_run0_eq

def box17501_6_gram18 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_6_gram18_checked : box17501_6_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram18_run (by decide +kernel)

def box17501_6_gram10 : Tree 12 := .split 0 0x0 2 3 (49030819667343) box17501_6_gram11 box17501_6_gram18
private theorem box17501_6_gram10_checked : box17501_6_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_6_gram10_run box17501_6_gram10_left_eq box17501_6_gram10_right_eq box17501_6_gram11_checked box17501_6_gram18_checked

def box17501_6_gram2 : Tree 12 := .split 0 0x0 3 6 (-159796477886777) box17501_6_gram3 box17501_6_gram10
private theorem box17501_6_gram2_checked : box17501_6_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram2_run box17501_6_gram2_left_eq box17501_6_gram2_right_eq box17501_6_gram3_checked box17501_6_gram10_checked

private def box17501_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_6_gram19_run0 : Option (Grid 12) := box17501_6_gram19_run0Rows.map Grid.ofRows
private theorem box17501_6_gram19_run0_eq : (box17501_6_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_6_gram19_run0 := by decide +kernel

private theorem box17501_6_gram19_run : box17501_6_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_6_gram19_run0 :=
  box17501_6_gram19_run0_eq

def box17501_6_gram19 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_6_gram19_checked : box17501_6_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram19_run (by decide +kernel)

def box17501_6_gram1 : Tree 12 := .split 1 0x3260 2 3 (77997531248709) box17501_6_gram2 box17501_6_gram19
private theorem box17501_6_gram1_checked : box17501_6_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram1_run box17501_6_gram1_left_eq box17501_6_gram1_right_eq box17501_6_gram2_checked box17501_6_gram19_checked

private def box17501_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863))).map Grid.toRows)
private def box17501_6_gram20_run0 : Option (Grid 12) := box17501_6_gram20_run0Rows.map Grid.ofRows
private theorem box17501_6_gram20_run0_eq : (box17501_6_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863)) = box17501_6_gram20_run0 := by decide +kernel

private theorem box17501_6_gram20_run : box17501_6_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863) = box17501_6_gram20_run0 :=
  box17501_6_gram20_run0_eq

private def box17501_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram20_run0 0 0 2 3 (79056609740568) false).map Grid.toRows)
private def box17501_6_gram20_left : Option (Grid 12) := box17501_6_gram20_leftRows.map Grid.ofRows
private theorem box17501_6_gram20_left_eq : splitChild? row17501Orientation.signs box17501_6_gram20_run0 0 0 2 3 (79056609740568) false = box17501_6_gram20_left := by decide +kernel

private def box17501_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram20_run0 0 0 2 3 (79056609740568) true).map Grid.toRows)
private def box17501_6_gram20_right : Option (Grid 12) := box17501_6_gram20_rightRows.map Grid.ofRows
private theorem box17501_6_gram20_right_eq : splitChild? row17501Orientation.signs box17501_6_gram20_run0 0 0 2 3 (79056609740568) true = box17501_6_gram20_right := by decide +kernel

private def box17501_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram20_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_6_gram21_run0 : Option (Grid 12) := box17501_6_gram21_run0Rows.map Grid.ofRows
private theorem box17501_6_gram21_run0_eq : (box17501_6_gram20_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_6_gram21_run0 := by decide +kernel

private theorem box17501_6_gram21_run : box17501_6_gram20_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_6_gram21_run0 :=
  box17501_6_gram21_run0_eq

private def box17501_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram21_run0 0 0 3 6 (-66641564686245) false).map Grid.toRows)
private def box17501_6_gram21_left : Option (Grid 12) := box17501_6_gram21_leftRows.map Grid.ofRows
private theorem box17501_6_gram21_left_eq : splitChild? row17501Orientation.signs box17501_6_gram21_run0 0 0 3 6 (-66641564686245) false = box17501_6_gram21_left := by decide +kernel

private def box17501_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram21_run0 0 0 3 6 (-66641564686245) true).map Grid.toRows)
private def box17501_6_gram21_right : Option (Grid 12) := box17501_6_gram21_rightRows.map Grid.ofRows
private theorem box17501_6_gram21_right_eq : splitChild? row17501Orientation.signs box17501_6_gram21_run0 0 0 3 6 (-66641564686245) true = box17501_6_gram21_right := by decide +kernel

private theorem box17501_6_gram22_run : box17501_6_gram21_left.bind (run row17501Orientation.signs 0 0x0) = box17501_6_gram21_left :=
  run_from_zero row17501Orientation.signs 0 box17501_6_gram21_left

private def box17501_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram21_left 0 0 2 3 (49560358913273) false).map Grid.toRows)
private def box17501_6_gram22_left : Option (Grid 12) := box17501_6_gram22_leftRows.map Grid.ofRows
private theorem box17501_6_gram22_left_eq : splitChild? row17501Orientation.signs box17501_6_gram21_left 0 0 2 3 (49560358913273) false = box17501_6_gram22_left := by decide +kernel

private def box17501_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram21_left 0 0 2 3 (49560358913273) true).map Grid.toRows)
private def box17501_6_gram22_right : Option (Grid 12) := box17501_6_gram22_rightRows.map Grid.ofRows
private theorem box17501_6_gram22_right_eq : splitChild? row17501Orientation.signs box17501_6_gram21_left 0 0 2 3 (49560358913273) true = box17501_6_gram22_right := by decide +kernel

private def box17501_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram22_left.bind (run row17501Orientation.signs 3 0x803221305320))).map Grid.toRows)
private def box17501_6_gram23_run0 : Option (Grid 12) := box17501_6_gram23_run0Rows.map Grid.ofRows
private theorem box17501_6_gram23_run0_eq : (box17501_6_gram22_left.bind (run row17501Orientation.signs 3 0x803221305320)) = box17501_6_gram23_run0 := by decide +kernel

private theorem box17501_6_gram23_run : box17501_6_gram22_left.bind (run row17501Orientation.signs 3 0x803221305320) = box17501_6_gram23_run0 :=
  box17501_6_gram23_run0_eq

private def box17501_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram23_run0 0 0 3 6 (-89930292986378) false).map Grid.toRows)
private def box17501_6_gram23_left : Option (Grid 12) := box17501_6_gram23_leftRows.map Grid.ofRows
private theorem box17501_6_gram23_left_eq : splitChild? row17501Orientation.signs box17501_6_gram23_run0 0 0 3 6 (-89930292986378) false = box17501_6_gram23_left := by decide +kernel

private def box17501_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_6_gram23_run0 0 0 3 6 (-89930292986378) true).map Grid.toRows)
private def box17501_6_gram23_right : Option (Grid 12) := box17501_6_gram23_rightRows.map Grid.ofRows
private theorem box17501_6_gram23_right_eq : splitChild? row17501Orientation.signs box17501_6_gram23_run0 0 0 3 6 (-89930292986378) true = box17501_6_gram23_right := by decide +kernel

private def box17501_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221606130619360838063518285328032918082968096928398635362))).map Grid.toRows)
private def box17501_6_gram24_run0 : Option (Grid 12) := box17501_6_gram24_run0Rows.map Grid.ofRows
private theorem box17501_6_gram24_run0_eq : (box17501_6_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221606130619360838063518285328032918082968096928398635362)) = box17501_6_gram24_run0 := by decide +kernel

private theorem box17501_6_gram24_run : box17501_6_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221606130619360838063518285328032918082968096928398635362) = box17501_6_gram24_run0 :=
  box17501_6_gram24_run0_eq

def box17501_6_gram24 : Tree 12 := .close 16 0x1063615221606130619360838063518285328032918082968096928398635362
private theorem box17501_6_gram24_checked : box17501_6_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box17501_6_gram24_run (by decide +kernel)

private def box17501_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram23_right.bind (run row17501Orientation.signs 2 0x52635362))).map Grid.toRows)
private def box17501_6_gram25_run0 : Option (Grid 12) := box17501_6_gram25_run0Rows.map Grid.ofRows
private theorem box17501_6_gram25_run0_eq : (box17501_6_gram23_right.bind (run row17501Orientation.signs 2 0x52635362)) = box17501_6_gram25_run0 := by decide +kernel

private theorem box17501_6_gram25_run : box17501_6_gram23_right.bind (run row17501Orientation.signs 2 0x52635362) = box17501_6_gram25_run0 :=
  box17501_6_gram25_run0_eq

def box17501_6_gram25 : Tree 12 := .close 2 0x52635362
private theorem box17501_6_gram25_checked : box17501_6_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram25_run (by decide +kernel)

def box17501_6_gram23 : Tree 12 := .split 3 0x803221305320 3 6 (-89930292986378) box17501_6_gram24 box17501_6_gram25
private theorem box17501_6_gram23_checked : box17501_6_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram23_run box17501_6_gram23_left_eq box17501_6_gram23_right_eq box17501_6_gram24_checked box17501_6_gram25_checked

private def box17501_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram22_right.bind (run row17501Orientation.signs 7 0x8062803260323241432182302130))).map Grid.toRows)
private def box17501_6_gram26_run0 : Option (Grid 12) := box17501_6_gram26_run0Rows.map Grid.ofRows
private theorem box17501_6_gram26_run0_eq : (box17501_6_gram22_right.bind (run row17501Orientation.signs 7 0x8062803260323241432182302130)) = box17501_6_gram26_run0 := by decide +kernel

private theorem box17501_6_gram26_run : box17501_6_gram22_right.bind (run row17501Orientation.signs 7 0x8062803260323241432182302130) = box17501_6_gram26_run0 :=
  box17501_6_gram26_run0_eq

def box17501_6_gram26 : Tree 12 := .close 7 0x8062803260323241432182302130
private theorem box17501_6_gram26_checked : box17501_6_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram26_run (by decide +kernel)

def box17501_6_gram22 : Tree 12 := .split 0 0x0 2 3 (49560358913273) box17501_6_gram23 box17501_6_gram26
private theorem box17501_6_gram22_checked : box17501_6_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram22_run box17501_6_gram22_left_eq box17501_6_gram22_right_eq box17501_6_gram23_checked box17501_6_gram26_checked

private def box17501_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_6_gram27_run0 : Option (Grid 12) := box17501_6_gram27_run0Rows.map Grid.ofRows
private theorem box17501_6_gram27_run0_eq : (box17501_6_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_6_gram27_run0 := by decide +kernel

private theorem box17501_6_gram27_run : box17501_6_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_6_gram27_run0 :=
  box17501_6_gram27_run0_eq

def box17501_6_gram27 : Tree 12 := .close 3 0x603161306183
private theorem box17501_6_gram27_checked : box17501_6_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram27_run (by decide +kernel)

def box17501_6_gram21 : Tree 12 := .split 2 0x61202130 3 6 (-66641564686245) box17501_6_gram22 box17501_6_gram27
private theorem box17501_6_gram21_checked : box17501_6_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box17501_6_gram21_run box17501_6_gram21_left_eq box17501_6_gram21_right_eq box17501_6_gram22_checked box17501_6_gram27_checked

private def box17501_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_6_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_6_gram28_run0 : Option (Grid 12) := box17501_6_gram28_run0Rows.map Grid.ofRows
private theorem box17501_6_gram28_run0_eq : (box17501_6_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_6_gram28_run0 := by decide +kernel

private theorem box17501_6_gram28_run : box17501_6_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_6_gram28_run0 :=
  box17501_6_gram28_run0_eq

def box17501_6_gram28 : Tree 12 := .close 1 0x8230
private theorem box17501_6_gram28_checked : box17501_6_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_6_gram28_run (by decide +kernel)

def box17501_6_gram20 : Tree 12 := .split 3 0x539680969863 2 3 (79056609740568) box17501_6_gram21 box17501_6_gram28
private theorem box17501_6_gram20_checked : box17501_6_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_6_gram20_run box17501_6_gram20_left_eq box17501_6_gram20_right_eq box17501_6_gram21_checked box17501_6_gram28_checked

def box17501_6_gram0 : Tree 12 := .split 5 0x4031b28797a542657382 3 6 (-113219021286511) box17501_6_gram1 box17501_6_gram20
private theorem box17501_6_gram0_checked : box17501_6_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_6_start = true :=
  Tree.checkToFrom_split_eq box17501_6_gram0_run box17501_6_gram0_left_eq box17501_6_gram0_right_eq box17501_6_gram1_checked box17501_6_gram20_checked

def box17501_6 : CoherenceTree 12 := .box box17501_6_gram0

theorem box17501_6_checked : box17501_6.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17501_6_gram0)
    box17501_6_start_eq box17501_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

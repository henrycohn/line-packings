module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27677_11_start : Option (Grid 12) := box27677_11_startRows.map Grid.ofRows
private theorem box27677_11_start_eq : (some (angleStart row27677Pattern row27677Cuts (207851678114774, 208221114021707))) = box27677_11_start := by decide +kernel

private def box27677_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_start.bind (run row27677Orientation.signs 5 0x84724390328021303210))).map Grid.toRows)
private def box27677_11_gram0_run0 : Option (Grid 12) := box27677_11_gram0_run0Rows.map Grid.ofRows
private theorem box27677_11_gram0_run0_eq : (box27677_11_start.bind (run row27677Orientation.signs 5 0x84724390328021303210)) = box27677_11_gram0_run0 := by decide +kernel

private theorem box27677_11_gram0_run : box27677_11_start.bind (run row27677Orientation.signs 5 0x84724390328021303210) = box27677_11_gram0_run0 :=
  box27677_11_gram0_run0_eq

private def box27677_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram0_run0 0 0 3 4 (128646254042440) false).map Grid.toRows)
private def box27677_11_gram0_left : Option (Grid 12) := box27677_11_gram0_leftRows.map Grid.ofRows
private theorem box27677_11_gram0_left_eq : splitChild? row27677Orientation.signs box27677_11_gram0_run0 0 0 3 4 (128646254042440) false = box27677_11_gram0_left := by decide +kernel

private def box27677_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram0_run0 0 0 3 4 (128646254042440) true).map Grid.toRows)
private def box27677_11_gram0_right : Option (Grid 12) := box27677_11_gram0_rightRows.map Grid.ofRows
private theorem box27677_11_gram0_right_eq : splitChild? row27677Orientation.signs box27677_11_gram0_run0 0 0 3 4 (128646254042440) true = box27677_11_gram0_right := by decide +kernel

private def box27677_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_11_gram1_run0 : Option (Grid 12) := box27677_11_gram1_run0Rows.map Grid.ofRows
private theorem box27677_11_gram1_run0_eq : (box27677_11_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_11_gram1_run0 := by decide +kernel

private theorem box27677_11_gram1_run : box27677_11_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_11_gram1_run0 :=
  box27677_11_gram1_run0_eq

private def box27677_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_run0 0 0 1 7 (-98134611637603) false).map Grid.toRows)
private def box27677_11_gram1_left : Option (Grid 12) := box27677_11_gram1_leftRows.map Grid.ofRows
private theorem box27677_11_gram1_left_eq : splitChild? row27677Orientation.signs box27677_11_gram1_run0 0 0 1 7 (-98134611637603) false = box27677_11_gram1_left := by decide +kernel

private def box27677_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_run0 0 0 1 7 (-98134611637603) true).map Grid.toRows)
private def box27677_11_gram1_right : Option (Grid 12) := box27677_11_gram1_rightRows.map Grid.ofRows
private theorem box27677_11_gram1_right_eq : splitChild? row27677Orientation.signs box27677_11_gram1_run0 0 0 1 7 (-98134611637603) true = box27677_11_gram1_right := by decide +kernel

private theorem box27677_11_gram2_run : box27677_11_gram1_left.bind (run row27677Orientation.signs 0 0x0) = box27677_11_gram1_left :=
  run_from_zero row27677Orientation.signs 0 box27677_11_gram1_left

private def box27677_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_left 0 0 3 4 (88858824052806) false).map Grid.toRows)
private def box27677_11_gram2_left : Option (Grid 12) := box27677_11_gram2_leftRows.map Grid.ofRows
private theorem box27677_11_gram2_left_eq : splitChild? row27677Orientation.signs box27677_11_gram1_left 0 0 3 4 (88858824052806) false = box27677_11_gram2_left := by decide +kernel

private def box27677_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_left 0 0 3 4 (88858824052806) true).map Grid.toRows)
private def box27677_11_gram2_right : Option (Grid 12) := box27677_11_gram2_rightRows.map Grid.ofRows
private theorem box27677_11_gram2_right_eq : splitChild? row27677Orientation.signs box27677_11_gram1_left 0 0 3 4 (88858824052806) true = box27677_11_gram2_right := by decide +kernel

private def box27677_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240))).map Grid.toRows)
private def box27677_11_gram3_run0 : Option (Grid 12) := box27677_11_gram3_run0Rows.map Grid.ofRows
private theorem box27677_11_gram3_run0_eq : (box27677_11_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240)) = box27677_11_gram3_run0 := by decide +kernel

private theorem box27677_11_gram3_run : box27677_11_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240) = box27677_11_gram3_run0 :=
  box27677_11_gram3_run0_eq

def box27677_11_gram3 : Tree 12 := .close 5 0x20755243754154313240
private theorem box27677_11_gram3_checked : box27677_11_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram3_run (by decide +kernel)

private def box27677_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031))).map Grid.toRows)
private def box27677_11_gram4_run0 : Option (Grid 12) := box27677_11_gram4_run0Rows.map Grid.ofRows
private theorem box27677_11_gram4_run0_eq : (box27677_11_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031)) = box27677_11_gram4_run0 := by decide +kernel

private theorem box27677_11_gram4_run : box27677_11_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031) = box27677_11_gram4_run0 :=
  box27677_11_gram4_run0_eq

def box27677_11_gram4 : Tree 12 := .close 5 0x91749742924092314031
private theorem box27677_11_gram4_checked : box27677_11_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_11_gram4_run (by decide +kernel)

def box27677_11_gram2 : Tree 12 := .split 0 0x0 3 4 (88858824052806) box27677_11_gram3 box27677_11_gram4
private theorem box27677_11_gram2_checked : box27677_11_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_11_gram2_run box27677_11_gram2_left_eq box27677_11_gram2_right_eq box27677_11_gram3_checked box27677_11_gram4_checked

private theorem box27677_11_gram5_run : box27677_11_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_11_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_11_gram1_right

private def box27677_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_right 0 0 3 4 (88858824052806) false).map Grid.toRows)
private def box27677_11_gram5_left : Option (Grid 12) := box27677_11_gram5_leftRows.map Grid.ofRows
private theorem box27677_11_gram5_left_eq : splitChild? row27677Orientation.signs box27677_11_gram1_right 0 0 3 4 (88858824052806) false = box27677_11_gram5_left := by decide +kernel

private def box27677_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram1_right 0 0 3 4 (88858824052806) true).map Grid.toRows)
private def box27677_11_gram5_right : Option (Grid 12) := box27677_11_gram5_rightRows.map Grid.ofRows
private theorem box27677_11_gram5_right_eq : splitChild? row27677Orientation.signs box27677_11_gram1_right 0 0 3 4 (88858824052806) true = box27677_11_gram5_right := by decide +kernel

private def box27677_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram5_left.bind (run row27677Orientation.signs 23 0x92b7b275b1745243974297419240324092b7b2757194974297414031439092409243524391439043543192314031))).map Grid.toRows)
private def box27677_11_gram6_run0 : Option (Grid 12) := box27677_11_gram6_run0Rows.map Grid.ofRows
private theorem box27677_11_gram6_run0_eq : (box27677_11_gram5_left.bind (run row27677Orientation.signs 23 0x92b7b275b1745243974297419240324092b7b2757194974297414031439092409243524391439043543192314031)) = box27677_11_gram6_run0 := by decide +kernel

private theorem box27677_11_gram6_run : box27677_11_gram5_left.bind (run row27677Orientation.signs 23 0x92b7b275b1745243974297419240324092b7b2757194974297414031439092409243524391439043543192314031) = box27677_11_gram6_run0 :=
  box27677_11_gram6_run0_eq

private def box27677_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram6_run0 0 0 1 7 (-48395375033209) false).map Grid.toRows)
private def box27677_11_gram6_left : Option (Grid 12) := box27677_11_gram6_leftRows.map Grid.ofRows
private theorem box27677_11_gram6_left_eq : splitChild? row27677Orientation.signs box27677_11_gram6_run0 0 0 1 7 (-48395375033209) false = box27677_11_gram6_left := by decide +kernel

private def box27677_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram6_run0 0 0 1 7 (-48395375033209) true).map Grid.toRows)
private def box27677_11_gram6_right : Option (Grid 12) := box27677_11_gram6_rightRows.map Grid.ofRows
private theorem box27677_11_gram6_right_eq : splitChild? row27677Orientation.signs box27677_11_gram6_run0 0 0 1 7 (-48395375033209) true = box27677_11_gram6_right := by decide +kernel

private def box27677_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram6_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_11_gram7_run0 : Option (Grid 12) := box27677_11_gram7_run0Rows.map Grid.ofRows
private theorem box27677_11_gram7_run0_eq : (box27677_11_gram6_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_11_gram7_run0 := by decide +kernel

private theorem box27677_11_gram7_run : box27677_11_gram6_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_11_gram7_run0 :=
  box27677_11_gram7_run0_eq

def box27677_11_gram7 : Tree 12 := .close 1 0x9174
private theorem box27677_11_gram7_checked : box27677_11_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram7_run (by decide +kernel)

private def box27677_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram6_right.bind (run row27677Orientation.signs 8 0x429092b7b294b473b253b37197417341))).map Grid.toRows)
private def box27677_11_gram8_run0 : Option (Grid 12) := box27677_11_gram8_run0Rows.map Grid.ofRows
private theorem box27677_11_gram8_run0_eq : (box27677_11_gram6_right.bind (run row27677Orientation.signs 8 0x429092b7b294b473b253b37197417341)) = box27677_11_gram8_run0 := by decide +kernel

private theorem box27677_11_gram8_run : box27677_11_gram6_right.bind (run row27677Orientation.signs 8 0x429092b7b294b473b253b37197417341) = box27677_11_gram8_run0 :=
  box27677_11_gram8_run0_eq

def box27677_11_gram8 : Tree 12 := .close 8 0x429092b7b294b473b253b37197417341
private theorem box27677_11_gram8_checked : box27677_11_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27677_11_gram8_run (by decide +kernel)

def box27677_11_gram6 : Tree 12 := .split 23 0x92b7b275b1745243974297419240324092b7b2757194974297414031439092409243524391439043543192314031 1 7 (-48395375033209) box27677_11_gram7 box27677_11_gram8
private theorem box27677_11_gram6_checked : box27677_11_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27677_11_gram6_run box27677_11_gram6_left_eq box27677_11_gram6_right_eq box27677_11_gram7_checked box27677_11_gram8_checked

private def box27677_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram5_right.bind (run row27677Orientation.signs 20 0xb17492b7974292b77194974292b7974292b7b2a7a287974287322130734292403240914392314031))).map Grid.toRows)
private def box27677_11_gram9_run0 : Option (Grid 12) := box27677_11_gram9_run0Rows.map Grid.ofRows
private theorem box27677_11_gram9_run0_eq : (box27677_11_gram5_right.bind (run row27677Orientation.signs 20 0xb17492b7974292b77194974292b7974292b7b2a7a287974287322130734292403240914392314031)) = box27677_11_gram9_run0 := by decide +kernel

private theorem box27677_11_gram9_run : box27677_11_gram5_right.bind (run row27677Orientation.signs 20 0xb17492b7974292b77194974292b7974292b7b2a7a287974287322130734292403240914392314031) = box27677_11_gram9_run0 :=
  box27677_11_gram9_run0_eq

private def box27677_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram9_run0 0 0 1 7 (-56190830201915) false).map Grid.toRows)
private def box27677_11_gram9_left : Option (Grid 12) := box27677_11_gram9_leftRows.map Grid.ofRows
private theorem box27677_11_gram9_left_eq : splitChild? row27677Orientation.signs box27677_11_gram9_run0 0 0 1 7 (-56190830201915) false = box27677_11_gram9_left := by decide +kernel

private def box27677_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram9_run0 0 0 1 7 (-56190830201915) true).map Grid.toRows)
private def box27677_11_gram9_right : Option (Grid 12) := box27677_11_gram9_rightRows.map Grid.ofRows
private theorem box27677_11_gram9_right_eq : splitChild? row27677Orientation.signs box27677_11_gram9_run0 0 0 1 7 (-56190830201915) true = box27677_11_gram9_right := by decide +kernel

private def box27677_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram9_left.bind (run row27677Orientation.signs 9 0x2190912092b721949174b253b37197417341))).map Grid.toRows)
private def box27677_11_gram10_run0 : Option (Grid 12) := box27677_11_gram10_run0Rows.map Grid.ofRows
private theorem box27677_11_gram10_run0_eq : (box27677_11_gram9_left.bind (run row27677Orientation.signs 9 0x2190912092b721949174b253b37197417341)) = box27677_11_gram10_run0 := by decide +kernel

private theorem box27677_11_gram10_run : box27677_11_gram9_left.bind (run row27677Orientation.signs 9 0x2190912092b721949174b253b37197417341) = box27677_11_gram10_run0 :=
  box27677_11_gram10_run0_eq

def box27677_11_gram10 : Tree 12 := .close 9 0x2190912092b721949174b253b37197417341
private theorem box27677_11_gram10_checked : box27677_11_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram10_run (by decide +kernel)

private def box27677_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram9_right.bind (run row27677Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27677_11_gram11_run0 : Option (Grid 12) := box27677_11_gram11_run0Rows.map Grid.ofRows
private theorem box27677_11_gram11_run0_eq : (box27677_11_gram9_right.bind (run row27677Orientation.signs 1 0xb174)) = box27677_11_gram11_run0 := by decide +kernel

private theorem box27677_11_gram11_run : box27677_11_gram9_right.bind (run row27677Orientation.signs 1 0xb174) = box27677_11_gram11_run0 :=
  box27677_11_gram11_run0_eq

private def box27677_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram11_run0 0 0 3 4 (108752539047623) false).map Grid.toRows)
private def box27677_11_gram11_left : Option (Grid 12) := box27677_11_gram11_leftRows.map Grid.ofRows
private theorem box27677_11_gram11_left_eq : splitChild? row27677Orientation.signs box27677_11_gram11_run0 0 0 3 4 (108752539047623) false = box27677_11_gram11_left := by decide +kernel

private def box27677_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram11_run0 0 0 3 4 (108752539047623) true).map Grid.toRows)
private def box27677_11_gram11_right : Option (Grid 12) := box27677_11_gram11_rightRows.map Grid.ofRows
private theorem box27677_11_gram11_right_eq : splitChild? row27677Orientation.signs box27677_11_gram11_run0 0 0 3 4 (108752539047623) true = box27677_11_gram11_right := by decide +kernel

private def box27677_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram11_left.bind (run row27677Orientation.signs 28 0x924092b7b29497424290924092b7b2535243974254329741423192403240213092b7b394b4735273b253524391437342b371734140313240))).map Grid.toRows)
private def box27677_11_gram12_run0 : Option (Grid 12) := box27677_11_gram12_run0Rows.map Grid.ofRows
private theorem box27677_11_gram12_run0_eq : (box27677_11_gram11_left.bind (run row27677Orientation.signs 28 0x924092b7b29497424290924092b7b2535243974254329741423192403240213092b7b394b4735273b253524391437342b371734140313240)) = box27677_11_gram12_run0 := by decide +kernel

private theorem box27677_11_gram12_run : box27677_11_gram11_left.bind (run row27677Orientation.signs 28 0x924092b7b29497424290924092b7b2535243974254329741423192403240213092b7b394b4735273b253524391437342b371734140313240) = box27677_11_gram12_run0 :=
  box27677_11_gram12_run0_eq

def box27677_11_gram12 : Tree 12 := .close 28 0x924092b7b29497424290924092b7b2535243974254329741423192403240213092b7b394b4735273b253524391437342b371734140313240
private theorem box27677_11_gram12_checked : box27677_11_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram12_run (by decide +kernel)

private def box27677_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram11_right.bind (run row27677Orientation.signs 27 0x423142902130321092b7b2a7a28721949742874284329741423192402130321092b7b2a7a28721949143904397428742843242314031))).map Grid.toRows)
private def box27677_11_gram13_run0 : Option (Grid 12) := box27677_11_gram13_run0Rows.map Grid.ofRows
private theorem box27677_11_gram13_run0_eq : (box27677_11_gram11_right.bind (run row27677Orientation.signs 27 0x423142902130321092b7b2a7a28721949742874284329741423192402130321092b7b2a7a28721949143904397428742843242314031)) = box27677_11_gram13_run0 := by decide +kernel

private theorem box27677_11_gram13_run : box27677_11_gram11_right.bind (run row27677Orientation.signs 27 0x423142902130321092b7b2a7a28721949742874284329741423192402130321092b7b2a7a28721949143904397428742843242314031) = box27677_11_gram13_run0 :=
  box27677_11_gram13_run0_eq

def box27677_11_gram13 : Tree 12 := .close 27 0x423142902130321092b7b2a7a28721949742874284329741423192402130321092b7b2a7a28721949143904397428742843242314031
private theorem box27677_11_gram13_checked : box27677_11_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27677_11_gram13_run (by decide +kernel)

def box27677_11_gram11 : Tree 12 := .split 1 0xb174 3 4 (108752539047623) box27677_11_gram12 box27677_11_gram13
private theorem box27677_11_gram11_checked : box27677_11_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27677_11_gram11_run box27677_11_gram11_left_eq box27677_11_gram11_right_eq box27677_11_gram12_checked box27677_11_gram13_checked

def box27677_11_gram9 : Tree 12 := .split 20 0xb17492b7974292b77194974292b7974292b7b2a7a287974287322130734292403240914392314031 1 7 (-56190830201915) box27677_11_gram10 box27677_11_gram11
private theorem box27677_11_gram9_checked : box27677_11_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_11_gram9_run box27677_11_gram9_left_eq box27677_11_gram9_right_eq box27677_11_gram10_checked box27677_11_gram11_checked

def box27677_11_gram5 : Tree 12 := .split 0 0x0 3 4 (88858824052806) box27677_11_gram6 box27677_11_gram9
private theorem box27677_11_gram5_checked : box27677_11_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_11_gram5_run box27677_11_gram5_left_eq box27677_11_gram5_right_eq box27677_11_gram6_checked box27677_11_gram9_checked

def box27677_11_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-98134611637603) box27677_11_gram2 box27677_11_gram5
private theorem box27677_11_gram1_checked : box27677_11_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_11_gram1_run box27677_11_gram1_left_eq box27677_11_gram1_right_eq box27677_11_gram2_checked box27677_11_gram5_checked

private theorem box27677_11_gram14_run : box27677_11_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_11_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_11_gram0_right

private def box27677_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram0_right 0 0 1 7 (-98134611637603) false).map Grid.toRows)
private def box27677_11_gram14_left : Option (Grid 12) := box27677_11_gram14_leftRows.map Grid.ofRows
private theorem box27677_11_gram14_left_eq : splitChild? row27677Orientation.signs box27677_11_gram0_right 0 0 1 7 (-98134611637603) false = box27677_11_gram14_left := by decide +kernel

private def box27677_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram0_right 0 0 1 7 (-98134611637603) true).map Grid.toRows)
private def box27677_11_gram14_right : Option (Grid 12) := box27677_11_gram14_rightRows.map Grid.ofRows
private theorem box27677_11_gram14_right_eq : splitChild? row27677Orientation.signs box27677_11_gram0_right 0 0 1 7 (-98134611637603) true = box27677_11_gram14_right := by decide +kernel

private theorem box27677_11_gram15_run : box27677_11_gram14_left.bind (run row27677Orientation.signs 0 0x0) = box27677_11_gram14_left :=
  run_from_zero row27677Orientation.signs 0 box27677_11_gram14_left

private def box27677_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram14_left 0 0 3 4 (168433684032073) false).map Grid.toRows)
private def box27677_11_gram15_left : Option (Grid 12) := box27677_11_gram15_leftRows.map Grid.ofRows
private theorem box27677_11_gram15_left_eq : splitChild? row27677Orientation.signs box27677_11_gram14_left 0 0 3 4 (168433684032073) false = box27677_11_gram15_left := by decide +kernel

private def box27677_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram14_left 0 0 3 4 (168433684032073) true).map Grid.toRows)
private def box27677_11_gram15_right : Option (Grid 12) := box27677_11_gram15_rightRows.map Grid.ofRows
private theorem box27677_11_gram15_right_eq : splitChild? row27677Orientation.signs box27677_11_gram14_left 0 0 3 4 (168433684032073) true = box27677_11_gram15_right := by decide +kernel

private def box27677_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram15_left.bind (run row27677Orientation.signs 10 0x9174974292409231423192302130324091404031))).map Grid.toRows)
private def box27677_11_gram16_run0 : Option (Grid 12) := box27677_11_gram16_run0Rows.map Grid.ofRows
private theorem box27677_11_gram16_run0_eq : (box27677_11_gram15_left.bind (run row27677Orientation.signs 10 0x9174974292409231423192302130324091404031)) = box27677_11_gram16_run0 := by decide +kernel

private theorem box27677_11_gram16_run : box27677_11_gram15_left.bind (run row27677Orientation.signs 10 0x9174974292409231423192302130324091404031) = box27677_11_gram16_run0 :=
  box27677_11_gram16_run0_eq

def box27677_11_gram16 : Tree 12 := .close 10 0x9174974292409231423192302130324091404031
private theorem box27677_11_gram16_checked : box27677_11_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram16_run (by decide +kernel)

private def box27677_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram15_right.bind (run row27677Orientation.signs 24 0x108381428042843280323241423143212130321021848493843298402130321021872184807287428042843270414031))).map Grid.toRows)
private def box27677_11_gram17_run0 : Option (Grid 12) := box27677_11_gram17_run0Rows.map Grid.ofRows
private theorem box27677_11_gram17_run0_eq : (box27677_11_gram15_right.bind (run row27677Orientation.signs 24 0x108381428042843280323241423143212130321021848493843298402130321021872184807287428042843270414031)) = box27677_11_gram17_run0 := by decide +kernel

private theorem box27677_11_gram17_run : box27677_11_gram15_right.bind (run row27677Orientation.signs 24 0x108381428042843280323241423143212130321021848493843298402130321021872184807287428042843270414031) = box27677_11_gram17_run0 :=
  box27677_11_gram17_run0_eq

def box27677_11_gram17 : Tree 12 := .close 24 0x108381428042843280323241423143212130321021848493843298402130321021872184807287428042843270414031
private theorem box27677_11_gram17_checked : box27677_11_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27677_11_gram17_run (by decide +kernel)

def box27677_11_gram15 : Tree 12 := .split 0 0x0 3 4 (168433684032073) box27677_11_gram16 box27677_11_gram17
private theorem box27677_11_gram15_checked : box27677_11_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27677_11_gram15_run box27677_11_gram15_left_eq box27677_11_gram15_right_eq box27677_11_gram16_checked box27677_11_gram17_checked

private theorem box27677_11_gram18_run : box27677_11_gram14_right.bind (run row27677Orientation.signs 0 0x0) = box27677_11_gram14_right :=
  run_from_zero row27677Orientation.signs 0 box27677_11_gram14_right

private def box27677_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram14_right 0 0 3 4 (168433684032073) false).map Grid.toRows)
private def box27677_11_gram18_left : Option (Grid 12) := box27677_11_gram18_leftRows.map Grid.ofRows
private theorem box27677_11_gram18_left_eq : splitChild? row27677Orientation.signs box27677_11_gram14_right 0 0 3 4 (168433684032073) false = box27677_11_gram18_left := by decide +kernel

private def box27677_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_11_gram14_right 0 0 3 4 (168433684032073) true).map Grid.toRows)
private def box27677_11_gram18_right : Option (Grid 12) := box27677_11_gram18_rightRows.map Grid.ofRows
private theorem box27677_11_gram18_right_eq : splitChild? row27677Orientation.signs box27677_11_gram14_right 0 0 3 4 (168433684032073) true = box27677_11_gram18_right := by decide +kernel

private def box27677_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram18_left.bind (run row27677Orientation.signs 20 0x429092b797424231213092b7b2a7a287974287428432924032409231423192302130324091404031))).map Grid.toRows)
private def box27677_11_gram19_run0 : Option (Grid 12) := box27677_11_gram19_run0Rows.map Grid.ofRows
private theorem box27677_11_gram19_run0_eq : (box27677_11_gram18_left.bind (run row27677Orientation.signs 20 0x429092b797424231213092b7b2a7a287974287428432924032409231423192302130324091404031)) = box27677_11_gram19_run0 := by decide +kernel

private theorem box27677_11_gram19_run : box27677_11_gram18_left.bind (run row27677Orientation.signs 20 0x429092b797424231213092b7b2a7a287974287428432924032409231423192302130324091404031) = box27677_11_gram19_run0 :=
  box27677_11_gram19_run0_eq

def box27677_11_gram19 : Tree 12 := .close 20 0x429092b797424231213092b7b2a7a287974287428432924032409231423192302130324091404031
private theorem box27677_11_gram19_checked : box27677_11_gram19.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box27677_11_gram19_run (by decide +kernel)

private def box27677_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_11_gram18_right.bind (run row27677Orientation.signs 23 0x80323241804140318421432121303210218484938432423198402130321021848432803221303210218484324031))).map Grid.toRows)
private def box27677_11_gram20_run0 : Option (Grid 12) := box27677_11_gram20_run0Rows.map Grid.ofRows
private theorem box27677_11_gram20_run0_eq : (box27677_11_gram18_right.bind (run row27677Orientation.signs 23 0x80323241804140318421432121303210218484938432423198402130321021848432803221303210218484324031)) = box27677_11_gram20_run0 := by decide +kernel

private theorem box27677_11_gram20_run : box27677_11_gram18_right.bind (run row27677Orientation.signs 23 0x80323241804140318421432121303210218484938432423198402130321021848432803221303210218484324031) = box27677_11_gram20_run0 :=
  box27677_11_gram20_run0_eq

def box27677_11_gram20 : Tree 12 := .close 23 0x80323241804140318421432121303210218484938432423198402130321021848432803221303210218484324031
private theorem box27677_11_gram20_checked : box27677_11_gram20.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27677_11_gram20_run (by decide +kernel)

def box27677_11_gram18 : Tree 12 := .split 0 0x0 3 4 (168433684032073) box27677_11_gram19 box27677_11_gram20
private theorem box27677_11_gram18_checked : box27677_11_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27677_11_gram18_run box27677_11_gram18_left_eq box27677_11_gram18_right_eq box27677_11_gram19_checked box27677_11_gram20_checked

def box27677_11_gram14 : Tree 12 := .split 0 0x0 1 7 (-98134611637603) box27677_11_gram15 box27677_11_gram18
private theorem box27677_11_gram14_checked : box27677_11_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_11_gram14_run box27677_11_gram14_left_eq box27677_11_gram14_right_eq box27677_11_gram15_checked box27677_11_gram18_checked

def box27677_11_gram0 : Tree 12 := .split 5 0x84724390328021303210 3 4 (128646254042440) box27677_11_gram1 box27677_11_gram14
private theorem box27677_11_gram0_checked : box27677_11_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_11_start = true :=
  Tree.checkToFrom_split_eq box27677_11_gram0_run box27677_11_gram0_left_eq box27677_11_gram0_right_eq box27677_11_gram1_checked box27677_11_gram14_checked

def box27677_11 : CoherenceTree 12 := .box box27677_11_gram0

theorem box27677_11_checked : box27677_11.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27677_11_gram0)
    box27677_11_start_eq box27677_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

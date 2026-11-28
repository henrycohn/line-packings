module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12272_4_start : Option (Grid 12) := box12272_4_startRows.map Grid.ofRows
private theorem box12272_4_start_eq : (some (angleStart row12272Pattern row12272Cuts (205265626766245, 205635062673177))) = box12272_4_start := by decide +kernel

private def box12272_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_start.bind (run row12272Orientation.signs 15 0x2130321090412130321091a4a19421303210a2b591a4a041403121303210))).map Grid.toRows)
private def box12272_4_gram0_run0 : Option (Grid 12) := box12272_4_gram0_run0Rows.map Grid.ofRows
private theorem box12272_4_gram0_run0_eq : (box12272_4_start.bind (run row12272Orientation.signs 15 0x2130321090412130321091a4a19421303210a2b591a4a041403121303210)) = box12272_4_gram0_run0 := by decide +kernel

private theorem box12272_4_gram0_run : box12272_4_start.bind (run row12272Orientation.signs 15 0x2130321090412130321091a4a19421303210a2b591a4a041403121303210) = box12272_4_gram0_run0 :=
  box12272_4_gram0_run0_eq

private def box12272_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_run0 0 0 0 9 (-27876731255389) false).map Grid.toRows)
private def box12272_4_gram0_left : Option (Grid 12) := box12272_4_gram0_leftRows.map Grid.ofRows
private theorem box12272_4_gram0_left_eq : splitChild? row12272Orientation.signs box12272_4_gram0_run0 0 0 0 9 (-27876731255389) false = box12272_4_gram0_left := by decide +kernel

private def box12272_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_run0 0 0 0 9 (-27876731255389) true).map Grid.toRows)
private def box12272_4_gram0_right : Option (Grid 12) := box12272_4_gram0_rightRows.map Grid.ofRows
private theorem box12272_4_gram0_right_eq : splitChild? row12272Orientation.signs box12272_4_gram0_run0 0 0 0 9 (-27876731255389) true = box12272_4_gram0_right := by decide +kernel

private theorem box12272_4_gram1_run : box12272_4_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_4_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_4_gram0_left

private def box12272_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_left 0 0 0 9 (-114728718919259) false).map Grid.toRows)
private def box12272_4_gram1_left : Option (Grid 12) := box12272_4_gram1_leftRows.map Grid.ofRows
private theorem box12272_4_gram1_left_eq : splitChild? row12272Orientation.signs box12272_4_gram0_left 0 0 0 9 (-114728718919259) false = box12272_4_gram1_left := by decide +kernel

private def box12272_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_left 0 0 0 9 (-114728718919259) true).map Grid.toRows)
private def box12272_4_gram1_right : Option (Grid 12) := box12272_4_gram1_rightRows.map Grid.ofRows
private theorem box12272_4_gram1_right_eq : splitChild? row12272Orientation.signs box12272_4_gram0_left 0 0 0 9 (-114728718919259) true = box12272_4_gram1_right := by decide +kernel

private def box12272_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram1_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_4_gram2_run0 : Option (Grid 12) := box12272_4_gram2_run0Rows.map Grid.ofRows
private theorem box12272_4_gram2_run0_eq : (box12272_4_gram1_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_4_gram2_run0 := by decide +kernel

private theorem box12272_4_gram2_run : box12272_4_gram1_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_4_gram2_run0 :=
  box12272_4_gram2_run0_eq

private def box12272_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram2_run0 0 0 1 9 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram2_left : Option (Grid 12) := box12272_4_gram2_leftRows.map Grid.ofRows
private theorem box12272_4_gram2_left_eq : splitChild? row12272Orientation.signs box12272_4_gram2_run0 0 0 1 9 (84267444761791) false = box12272_4_gram2_left := by decide +kernel

private def box12272_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram2_run0 0 0 1 9 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram2_right : Option (Grid 12) := box12272_4_gram2_rightRows.map Grid.ofRows
private theorem box12272_4_gram2_right_eq : splitChild? row12272Orientation.signs box12272_4_gram2_run0 0 0 1 9 (84267444761791) true = box12272_4_gram2_right := by decide +kernel

private def box12272_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram2_left.bind (run row12272Orientation.signs 2 0x61949310))).map Grid.toRows)
private def box12272_4_gram3_run0 : Option (Grid 12) := box12272_4_gram3_run0Rows.map Grid.ofRows
private theorem box12272_4_gram3_run0_eq : (box12272_4_gram2_left.bind (run row12272Orientation.signs 2 0x61949310)) = box12272_4_gram3_run0 := by decide +kernel

private theorem box12272_4_gram3_run : box12272_4_gram2_left.bind (run row12272Orientation.signs 2 0x61949310) = box12272_4_gram3_run0 :=
  box12272_4_gram3_run0_eq

private def box12272_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram3_run0 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram3_left : Option (Grid 12) := box12272_4_gram3_leftRows.map Grid.ofRows
private theorem box12272_4_gram3_left_eq : splitChild? row12272Orientation.signs box12272_4_gram3_run0 0 0 1 2 (84267444761791) false = box12272_4_gram3_left := by decide +kernel

private def box12272_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram3_run0 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram3_right : Option (Grid 12) := box12272_4_gram3_rightRows.map Grid.ofRows
private theorem box12272_4_gram3_right_eq : splitChild? row12272Orientation.signs box12272_4_gram3_run0 0 0 1 2 (84267444761791) true = box12272_4_gram3_right := by decide +kernel

private def box12272_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram3_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_4_gram4_run0 : Option (Grid 12) := box12272_4_gram4_run0Rows.map Grid.ofRows
private theorem box12272_4_gram4_run0_eq : (box12272_4_gram3_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_4_gram4_run0 := by decide +kernel

private theorem box12272_4_gram4_run : box12272_4_gram3_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_4_gram4_run0 :=
  box12272_4_gram4_run0_eq

private def box12272_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram4_run0 0 0 1 9 (51086192344850) false).map Grid.toRows)
private def box12272_4_gram4_left : Option (Grid 12) := box12272_4_gram4_leftRows.map Grid.ofRows
private theorem box12272_4_gram4_left_eq : splitChild? row12272Orientation.signs box12272_4_gram4_run0 0 0 1 9 (51086192344850) false = box12272_4_gram4_left := by decide +kernel

private def box12272_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram4_run0 0 0 1 9 (51086192344850) true).map Grid.toRows)
private def box12272_4_gram4_right : Option (Grid 12) := box12272_4_gram4_rightRows.map Grid.ofRows
private theorem box12272_4_gram4_right_eq : splitChild? row12272Orientation.signs box12272_4_gram4_run0 0 0 1 9 (51086192344850) true = box12272_4_gram4_right := by decide +kernel

private def box12272_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram4_left.bind (run row12272Orientation.signs 28 0xa291a271926172619231a240423021307296a09490623291934192314231403143106094934140314310421040314310a194619443914091))).map Grid.toRows)
private def box12272_4_gram5_run0 : Option (Grid 12) := box12272_4_gram5_run0Rows.map Grid.ofRows
private theorem box12272_4_gram5_run0_eq : (box12272_4_gram4_left.bind (run row12272Orientation.signs 28 0xa291a271926172619231a240423021307296a09490623291934192314231403143106094934140314310421040314310a194619443914091)) = box12272_4_gram5_run0 := by decide +kernel

private theorem box12272_4_gram5_run : box12272_4_gram4_left.bind (run row12272Orientation.signs 28 0xa291a271926172619231a240423021307296a09490623291934192314231403143106094934140314310421040314310a194619443914091) = box12272_4_gram5_run0 :=
  box12272_4_gram5_run0_eq

def box12272_4_gram5 : Tree 12 := .close 28 0xa291a271926172619231a240423021307296a09490623291934192314231403143106094934140314310421040314310a194619443914091
private theorem box12272_4_gram5_checked : box12272_4_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram5_run (by decide +kernel)

private def box12272_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram4_right.bind (run row12272Orientation.signs 11 0x61a97296a693a3919310a394a1944391923190319310))).map Grid.toRows)
private def box12272_4_gram6_run0 : Option (Grid 12) := box12272_4_gram6_run0Rows.map Grid.ofRows
private theorem box12272_4_gram6_run0_eq : (box12272_4_gram4_right.bind (run row12272Orientation.signs 11 0x61a97296a693a3919310a394a1944391923190319310)) = box12272_4_gram6_run0 := by decide +kernel

private theorem box12272_4_gram6_run : box12272_4_gram4_right.bind (run row12272Orientation.signs 11 0x61a97296a693a3919310a394a1944391923190319310) = box12272_4_gram6_run0 :=
  box12272_4_gram6_run0_eq

private def box12272_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram6_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box12272_4_gram6_left : Option (Grid 12) := box12272_4_gram6_leftRows.map Grid.ofRows
private theorem box12272_4_gram6_left_eq : splitChild? row12272Orientation.signs box12272_4_gram6_run0 0 0 1 2 (51086192344850) false = box12272_4_gram6_left := by decide +kernel

private def box12272_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram6_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box12272_4_gram6_right : Option (Grid 12) := box12272_4_gram6_rightRows.map Grid.ofRows
private theorem box12272_4_gram6_right_eq : splitChild? row12272Orientation.signs box12272_4_gram6_run0 0 0 1 2 (51086192344850) true = box12272_4_gram6_right := by decide +kernel

private def box12272_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram6_left.bind (run row12272Orientation.signs 6 0x72a1a2917261923161203210))).map Grid.toRows)
private def box12272_4_gram7_run0 : Option (Grid 12) := box12272_4_gram7_run0Rows.map Grid.ofRows
private theorem box12272_4_gram7_run0_eq : (box12272_4_gram6_left.bind (run row12272Orientation.signs 6 0x72a1a2917261923161203210)) = box12272_4_gram7_run0 := by decide +kernel

private theorem box12272_4_gram7_run : box12272_4_gram6_left.bind (run row12272Orientation.signs 6 0x72a1a2917261923161203210) = box12272_4_gram7_run0 :=
  box12272_4_gram7_run0_eq

def box12272_4_gram7 : Tree 12 := .close 6 0x72a1a2917261923161203210
private theorem box12272_4_gram7_checked : box12272_4_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram7_run (by decide +kernel)

private def box12272_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram6_right.bind (run row12272Orientation.signs 3 0x906260323210))).map Grid.toRows)
private def box12272_4_gram8_run0 : Option (Grid 12) := box12272_4_gram8_run0Rows.map Grid.ofRows
private theorem box12272_4_gram8_run0_eq : (box12272_4_gram6_right.bind (run row12272Orientation.signs 3 0x906260323210)) = box12272_4_gram8_run0 := by decide +kernel

private theorem box12272_4_gram8_run : box12272_4_gram6_right.bind (run row12272Orientation.signs 3 0x906260323210) = box12272_4_gram8_run0 :=
  box12272_4_gram8_run0_eq

def box12272_4_gram8 : Tree 12 := .close 3 0x906260323210
private theorem box12272_4_gram8_checked : box12272_4_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram8_run (by decide +kernel)

def box12272_4_gram6 : Tree 12 := .split 11 0x61a97296a693a3919310a394a1944391923190319310 1 2 (51086192344850) box12272_4_gram7 box12272_4_gram8
private theorem box12272_4_gram6_checked : box12272_4_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_4_gram6_run box12272_4_gram6_left_eq box12272_4_gram6_right_eq box12272_4_gram7_checked box12272_4_gram8_checked

def box12272_4_gram4 : Tree 12 := .split 2 0x61203210 1 9 (51086192344850) box12272_4_gram5 box12272_4_gram6
private theorem box12272_4_gram4_checked : box12272_4_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram4_run box12272_4_gram4_left_eq box12272_4_gram4_right_eq box12272_4_gram5_checked box12272_4_gram6_checked

private def box12272_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box12272_4_gram9_run0 : Option (Grid 12) := box12272_4_gram9_run0Rows.map Grid.ofRows
private theorem box12272_4_gram9_run0_eq : (box12272_4_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210)) = box12272_4_gram9_run0 := by decide +kernel

private theorem box12272_4_gram9_run : box12272_4_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210) = box12272_4_gram9_run0 :=
  box12272_4_gram9_run0_eq

def box12272_4_gram9 : Tree 12 := .close 5 0x90626032923121303210
private theorem box12272_4_gram9_checked : box12272_4_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram9_run (by decide +kernel)

def box12272_4_gram3 : Tree 12 := .split 2 0x61949310 1 2 (84267444761791) box12272_4_gram4 box12272_4_gram9
private theorem box12272_4_gram3_checked : box12272_4_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram3_run box12272_4_gram3_left_eq box12272_4_gram3_right_eq box12272_4_gram4_checked box12272_4_gram9_checked

private def box12272_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a940a9a096a671a731619060a96394a194a693a093a39143916091637190316190931061a991a4a194a693a3919031931091a4a394a19443919031931091a4a1946194))).map Grid.toRows)
private def box12272_4_gram10_run0 : Option (Grid 12) := box12272_4_gram10_run0Rows.map Grid.ofRows
private theorem box12272_4_gram10_run0_eq : (box12272_4_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a940a9a096a671a731619060a96394a194a693a093a39143916091637190316190931061a991a4a194a693a3919031931091a4a394a19443919031931091a4a1946194)) = box12272_4_gram10_run0 := by decide +kernel

private def box12272_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram10_run0.bind (run row12272Orientation.signs 7 0x316063406130632061a960a940a9))).map Grid.toRows)
private def box12272_4_gram10_run32 : Option (Grid 12) := box12272_4_gram10_run32Rows.map Grid.ofRows
private theorem box12272_4_gram10_run32_eq : (box12272_4_gram10_run0.bind (run row12272Orientation.signs 7 0x316063406130632061a960a940a9)) = box12272_4_gram10_run32 := by decide +kernel

private theorem box12272_4_gram10_run : box12272_4_gram2_right.bind (run row12272Orientation.signs 39 0x316063406130632061a960a940a9a096a671a731619060a96394a194a693a093a39143916091637190316190931061a991a4a194a693a3919031931091a4a394a19443919031931091a4a1946194) = box12272_4_gram10_run32 :=
  run_from_eq row12272Orientation.signs 32 7 0x316063406130632061a960a940a9a096a671a731619060a96394a194a693a093a39143916091637190316190931061a991a4a194a693a3919031931091a4a394a19443919031931091a4a1946194 box12272_4_gram10_run0_eq (box12272_4_gram10_run32_eq)

def box12272_4_gram10 : Tree 12 := .close 39 0x316063406130632061a960a940a9a096a671a731619060a96394a194a693a093a39143916091637190316190931061a991a4a194a693a3919031931091a4a394a19443919031931091a4a1946194
private theorem box12272_4_gram10_checked : box12272_4_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram10_run (by decide +kernel)

def box12272_4_gram2 : Tree 12 := .split 1 0xa098 1 9 (84267444761791) box12272_4_gram3 box12272_4_gram10
private theorem box12272_4_gram2_checked : box12272_4_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram2_run box12272_4_gram2_left_eq box12272_4_gram2_right_eq box12272_4_gram3_checked box12272_4_gram10_checked

private theorem box12272_4_gram11_run : box12272_4_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_4_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_4_gram1_right

private def box12272_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram1_right 0 0 1 9 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram11_left : Option (Grid 12) := box12272_4_gram11_leftRows.map Grid.ofRows
private theorem box12272_4_gram11_left_eq : splitChild? row12272Orientation.signs box12272_4_gram1_right 0 0 1 9 (84267444761791) false = box12272_4_gram11_left := by decide +kernel

private def box12272_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram1_right 0 0 1 9 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram11_right : Option (Grid 12) := box12272_4_gram11_rightRows.map Grid.ofRows
private theorem box12272_4_gram11_right_eq : splitChild? row12272Orientation.signs box12272_4_gram1_right 0 0 1 9 (84267444761791) true = box12272_4_gram11_right := by decide +kernel

private def box12272_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram11_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371))).map Grid.toRows)
private def box12272_4_gram12_run0 : Option (Grid 12) := box12272_4_gram12_run0Rows.map Grid.ofRows
private theorem box12272_4_gram12_run0_eq : (box12272_4_gram11_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371)) = box12272_4_gram12_run0 := by decide +kernel

private theorem box12272_4_gram12_run : box12272_4_gram11_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371) = box12272_4_gram12_run0 :=
  box12272_4_gram12_run0_eq

private def box12272_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram12_run0 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram12_left : Option (Grid 12) := box12272_4_gram12_leftRows.map Grid.ofRows
private theorem box12272_4_gram12_left_eq : splitChild? row12272Orientation.signs box12272_4_gram12_run0 0 0 1 2 (84267444761791) false = box12272_4_gram12_left := by decide +kernel

private def box12272_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram12_run0 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram12_right : Option (Grid 12) := box12272_4_gram12_rightRows.map Grid.ofRows
private theorem box12272_4_gram12_right_eq : splitChild? row12272Orientation.signs box12272_4_gram12_run0 0 0 1 2 (84267444761791) true = box12272_4_gram12_right := by decide +kernel

private def box12272_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram12_left.bind (run row12272Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12272_4_gram13_run0 : Option (Grid 12) := box12272_4_gram13_run0Rows.map Grid.ofRows
private theorem box12272_4_gram13_run0_eq : (box12272_4_gram12_left.bind (run row12272Orientation.signs 1 0x6120)) = box12272_4_gram13_run0 := by decide +kernel

private theorem box12272_4_gram13_run : box12272_4_gram12_left.bind (run row12272Orientation.signs 1 0x6120) = box12272_4_gram13_run0 :=
  box12272_4_gram13_run0_eq

private def box12272_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram13_run0 0 0 0 9 (-71302725087324) false).map Grid.toRows)
private def box12272_4_gram13_left : Option (Grid 12) := box12272_4_gram13_leftRows.map Grid.ofRows
private theorem box12272_4_gram13_left_eq : splitChild? row12272Orientation.signs box12272_4_gram13_run0 0 0 0 9 (-71302725087324) false = box12272_4_gram13_left := by decide +kernel

private def box12272_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram13_run0 0 0 0 9 (-71302725087324) true).map Grid.toRows)
private def box12272_4_gram13_right : Option (Grid 12) := box12272_4_gram13_rightRows.map Grid.ofRows
private theorem box12272_4_gram13_right_eq : splitChild? row12272Orientation.signs box12272_4_gram13_run0 0 0 0 9 (-71302725087324) true = box12272_4_gram13_right := by decide +kernel

private theorem box12272_4_gram14_run : box12272_4_gram13_left.bind (run row12272Orientation.signs 0 0x0) = box12272_4_gram13_left :=
  run_from_zero row12272Orientation.signs 0 box12272_4_gram13_left

private def box12272_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram13_left 0 0 1 9 (51086192344850) false).map Grid.toRows)
private def box12272_4_gram14_left : Option (Grid 12) := box12272_4_gram14_leftRows.map Grid.ofRows
private theorem box12272_4_gram14_left_eq : splitChild? row12272Orientation.signs box12272_4_gram13_left 0 0 1 9 (51086192344850) false = box12272_4_gram14_left := by decide +kernel

private def box12272_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram13_left 0 0 1 9 (51086192344850) true).map Grid.toRows)
private def box12272_4_gram14_right : Option (Grid 12) := box12272_4_gram14_rightRows.map Grid.ofRows
private theorem box12272_4_gram14_right_eq : splitChild? row12272Orientation.signs box12272_4_gram13_left 0 0 1 9 (51086192344850) true = box12272_4_gram14_right := by decide +kernel

private def box12272_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram14_left.bind (run row12272Orientation.signs 10 0x9172976272919271726172966194927197319310))).map Grid.toRows)
private def box12272_4_gram15_run0 : Option (Grid 12) := box12272_4_gram15_run0Rows.map Grid.ofRows
private theorem box12272_4_gram15_run0_eq : (box12272_4_gram14_left.bind (run row12272Orientation.signs 10 0x9172976272919271726172966194927197319310)) = box12272_4_gram15_run0 := by decide +kernel

private theorem box12272_4_gram15_run : box12272_4_gram14_left.bind (run row12272Orientation.signs 10 0x9172976272919271726172966194927197319310) = box12272_4_gram15_run0 :=
  box12272_4_gram15_run0_eq

def box12272_4_gram15 : Tree 12 := .close 10 0x9172976272919271726172966194927197319310
private theorem box12272_4_gram15_checked : box12272_4_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram15_run (by decide +kernel)

private def box12272_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram14_right.bind (run row12272Orientation.signs 6 0xa391a34143104031a1944391))).map Grid.toRows)
private def box12272_4_gram16_run0 : Option (Grid 12) := box12272_4_gram16_run0Rows.map Grid.ofRows
private theorem box12272_4_gram16_run0_eq : (box12272_4_gram14_right.bind (run row12272Orientation.signs 6 0xa391a34143104031a1944391)) = box12272_4_gram16_run0 := by decide +kernel

private theorem box12272_4_gram16_run : box12272_4_gram14_right.bind (run row12272Orientation.signs 6 0xa391a34143104031a1944391) = box12272_4_gram16_run0 :=
  box12272_4_gram16_run0_eq

private def box12272_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram16_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box12272_4_gram16_left : Option (Grid 12) := box12272_4_gram16_leftRows.map Grid.ofRows
private theorem box12272_4_gram16_left_eq : splitChild? row12272Orientation.signs box12272_4_gram16_run0 0 0 1 2 (51086192344850) false = box12272_4_gram16_left := by decide +kernel

private def box12272_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram16_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box12272_4_gram16_right : Option (Grid 12) := box12272_4_gram16_rightRows.map Grid.ofRows
private theorem box12272_4_gram16_right_eq : splitChild? row12272Orientation.signs box12272_4_gram16_run0 0 0 1 2 (51086192344850) true = box12272_4_gram16_right := by decide +kernel

private def box12272_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram16_left.bind (run row12272Orientation.signs 13 0x72a1a29172919271726161a97296a69392719731a32193213210))).map Grid.toRows)
private def box12272_4_gram17_run0 : Option (Grid 12) := box12272_4_gram17_run0Rows.map Grid.ofRows
private theorem box12272_4_gram17_run0_eq : (box12272_4_gram16_left.bind (run row12272Orientation.signs 13 0x72a1a29172919271726161a97296a69392719731a32193213210)) = box12272_4_gram17_run0 := by decide +kernel

private theorem box12272_4_gram17_run : box12272_4_gram16_left.bind (run row12272Orientation.signs 13 0x72a1a29172919271726161a97296a69392719731a32193213210) = box12272_4_gram17_run0 :=
  box12272_4_gram17_run0_eq

def box12272_4_gram17 : Tree 12 := .close 13 0x72a1a29172919271726161a97296a69392719731a32193213210
private theorem box12272_4_gram17_checked : box12272_4_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram17_run (by decide +kernel)

private def box12272_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram16_right.bind (run row12272Orientation.signs 12 0x6291926121906120921061a9a693906260329231a3213210))).map Grid.toRows)
private def box12272_4_gram18_run0 : Option (Grid 12) := box12272_4_gram18_run0Rows.map Grid.ofRows
private theorem box12272_4_gram18_run0_eq : (box12272_4_gram16_right.bind (run row12272Orientation.signs 12 0x6291926121906120921061a9a693906260329231a3213210)) = box12272_4_gram18_run0 := by decide +kernel

private theorem box12272_4_gram18_run : box12272_4_gram16_right.bind (run row12272Orientation.signs 12 0x6291926121906120921061a9a693906260329231a3213210) = box12272_4_gram18_run0 :=
  box12272_4_gram18_run0_eq

def box12272_4_gram18 : Tree 12 := .close 12 0x6291926121906120921061a9a693906260329231a3213210
private theorem box12272_4_gram18_checked : box12272_4_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram18_run (by decide +kernel)

def box12272_4_gram16 : Tree 12 := .split 6 0xa391a34143104031a1944391 1 2 (51086192344850) box12272_4_gram17 box12272_4_gram18
private theorem box12272_4_gram16_checked : box12272_4_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box12272_4_gram16_run box12272_4_gram16_left_eq box12272_4_gram16_right_eq box12272_4_gram17_checked box12272_4_gram18_checked

def box12272_4_gram14 : Tree 12 := .split 0 0x0 1 9 (51086192344850) box12272_4_gram15 box12272_4_gram16
private theorem box12272_4_gram14_checked : box12272_4_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram14_run box12272_4_gram14_left_eq box12272_4_gram14_right_eq box12272_4_gram15_checked box12272_4_gram16_checked

private def box12272_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram13_right.bind (run row12272Orientation.signs 32 0x9721974074967296976497a1a7919271973140317490a1407430931043107296a094a08470919271a04190417431403184904310729692714031439197319310))).map Grid.toRows)
private def box12272_4_gram19_run0 : Option (Grid 12) := box12272_4_gram19_run0Rows.map Grid.ofRows
private theorem box12272_4_gram19_run0_eq : (box12272_4_gram13_right.bind (run row12272Orientation.signs 32 0x9721974074967296976497a1a7919271973140317490a1407430931043107296a094a08470919271a04190417431403184904310729692714031439197319310)) = box12272_4_gram19_run0 := by decide +kernel

private theorem box12272_4_gram19_run : box12272_4_gram13_right.bind (run row12272Orientation.signs 32 0x9721974074967296976497a1a7919271973140317490a1407430931043107296a094a08470919271a04190417431403184904310729692714031439197319310) = box12272_4_gram19_run0 :=
  box12272_4_gram19_run0_eq

def box12272_4_gram19 : Tree 12 := .close 32 0x9721974074967296976497a1a7919271973140317490a1407430931043107296a094a08470919271a04190417431403184904310729692714031439197319310
private theorem box12272_4_gram19_checked : box12272_4_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram19_run (by decide +kernel)

def box12272_4_gram13 : Tree 12 := .split 1 0x6120 0 9 (-71302725087324) box12272_4_gram14 box12272_4_gram19
private theorem box12272_4_gram13_checked : box12272_4_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram13_run box12272_4_gram13_left_eq box12272_4_gram13_right_eq box12272_4_gram14_checked box12272_4_gram19_checked

private def box12272_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram12_right.bind (run row12272Orientation.signs 28 0xa291a27192617261a2417231213061203210a194426391626032923163214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_4_gram20_run0 : Option (Grid 12) := box12272_4_gram20_run0Rows.map Grid.ofRows
private theorem box12272_4_gram20_run0_eq : (box12272_4_gram12_right.bind (run row12272Orientation.signs 28 0xa291a27192617261a2417231213061203210a194426391626032923163214321213061204310321060324291923140312130431042103210)) = box12272_4_gram20_run0 := by decide +kernel

private theorem box12272_4_gram20_run : box12272_4_gram12_right.bind (run row12272Orientation.signs 28 0xa291a27192617261a2417231213061203210a194426391626032923163214321213061204310321060324291923140312130431042103210) = box12272_4_gram20_run0 :=
  box12272_4_gram20_run0_eq

def box12272_4_gram20 : Tree 12 := .close 28 0xa291a27192617261a2417231213061203210a194426391626032923163214321213061204310321060324291923140312130431042103210
private theorem box12272_4_gram20_checked : box12272_4_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram20_run (by decide +kernel)

def box12272_4_gram12 : Tree 12 := .split 7 0x403143104031a194619443919371 1 2 (84267444761791) box12272_4_gram13 box12272_4_gram20
private theorem box12272_4_gram12_checked : box12272_4_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram12_run box12272_4_gram12_left_eq box12272_4_gram12_right_eq box12272_4_gram13_checked box12272_4_gram20_checked

private def box12272_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram11_right.bind (run row12272Orientation.signs 14 0x619491a4a194a29191a4a194a34191a4a194a3914391937191a4a194))).map Grid.toRows)
private def box12272_4_gram21_run0 : Option (Grid 12) := box12272_4_gram21_run0Rows.map Grid.ofRows
private theorem box12272_4_gram21_run0_eq : (box12272_4_gram11_right.bind (run row12272Orientation.signs 14 0x619491a4a194a29191a4a194a34191a4a194a3914391937191a4a194)) = box12272_4_gram21_run0 := by decide +kernel

private theorem box12272_4_gram21_run : box12272_4_gram11_right.bind (run row12272Orientation.signs 14 0x619491a4a194a29191a4a194a34191a4a194a3914391937191a4a194) = box12272_4_gram21_run0 :=
  box12272_4_gram21_run0_eq

private def box12272_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram21_run0 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram21_left : Option (Grid 12) := box12272_4_gram21_leftRows.map Grid.ofRows
private theorem box12272_4_gram21_left_eq : splitChild? row12272Orientation.signs box12272_4_gram21_run0 0 0 1 2 (84267444761791) false = box12272_4_gram21_left := by decide +kernel

private def box12272_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram21_run0 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram21_right : Option (Grid 12) := box12272_4_gram21_rightRows.map Grid.ofRows
private theorem box12272_4_gram21_right_eq : splitChild? row12272Orientation.signs box12272_4_gram21_run0 0 0 1 2 (84267444761791) true = box12272_4_gram21_right := by decide +kernel

private def box12272_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram21_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_4_gram22_run0 : Option (Grid 12) := box12272_4_gram22_run0Rows.map Grid.ofRows
private theorem box12272_4_gram22_run0_eq : (box12272_4_gram21_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_4_gram22_run0 := by decide +kernel

private theorem box12272_4_gram22_run : box12272_4_gram21_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_4_gram22_run0 :=
  box12272_4_gram22_run0_eq

private def box12272_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram22_run0 0 0 0 9 (-71302725087324) false).map Grid.toRows)
private def box12272_4_gram22_left : Option (Grid 12) := box12272_4_gram22_leftRows.map Grid.ofRows
private theorem box12272_4_gram22_left_eq : splitChild? row12272Orientation.signs box12272_4_gram22_run0 0 0 0 9 (-71302725087324) false = box12272_4_gram22_left := by decide +kernel

private def box12272_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram22_run0 0 0 0 9 (-71302725087324) true).map Grid.toRows)
private def box12272_4_gram22_right : Option (Grid 12) := box12272_4_gram22_rightRows.map Grid.ofRows
private theorem box12272_4_gram22_right_eq : splitChild? row12272Orientation.signs box12272_4_gram22_run0 0 0 0 9 (-71302725087324) true = box12272_4_gram22_right := by decide +kernel

private def box12272_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310))).map Grid.toRows)
private def box12272_4_gram23_run0 : Option (Grid 12) := box12272_4_gram23_run0Rows.map Grid.ofRows
private theorem box12272_4_gram23_run0_eq : (box12272_4_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310)) = box12272_4_gram23_run0 := by decide +kernel

private theorem box12272_4_gram23_run : box12272_4_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310) = box12272_4_gram23_run0 :=
  box12272_4_gram23_run0_eq

private def box12272_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram23_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box12272_4_gram23_left : Option (Grid 12) := box12272_4_gram23_leftRows.map Grid.ofRows
private theorem box12272_4_gram23_left_eq : splitChild? row12272Orientation.signs box12272_4_gram23_run0 0 0 1 2 (51086192344850) false = box12272_4_gram23_left := by decide +kernel

private def box12272_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram23_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box12272_4_gram23_right : Option (Grid 12) := box12272_4_gram23_rightRows.map Grid.ofRows
private theorem box12272_4_gram23_right_eq : splitChild? row12272Orientation.signs box12272_4_gram23_run0 0 0 1 2 (51086192344850) true = box12272_4_gram23_right := by decide +kernel

private def box12272_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram23_left.bind (run row12272Orientation.signs 10 0x2173716272a132a1a391a2919231932161203210))).map Grid.toRows)
private def box12272_4_gram24_run0 : Option (Grid 12) := box12272_4_gram24_run0Rows.map Grid.ofRows
private theorem box12272_4_gram24_run0_eq : (box12272_4_gram23_left.bind (run row12272Orientation.signs 10 0x2173716272a132a1a391a2919231932161203210)) = box12272_4_gram24_run0 := by decide +kernel

private theorem box12272_4_gram24_run : box12272_4_gram23_left.bind (run row12272Orientation.signs 10 0x2173716272a132a1a391a2919231932161203210) = box12272_4_gram24_run0 :=
  box12272_4_gram24_run0_eq

def box12272_4_gram24 : Tree 12 := .close 10 0x2173716272a132a1a391a2919231932161203210
private theorem box12272_4_gram24_checked : box12272_4_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram24_run (by decide +kernel)

private def box12272_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram23_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172303210))).map Grid.toRows)
private def box12272_4_gram25_run0 : Option (Grid 12) := box12272_4_gram25_run0Rows.map Grid.ofRows
private theorem box12272_4_gram25_run0_eq : (box12272_4_gram23_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172303210)) = box12272_4_gram25_run0 := by decide +kernel

private theorem box12272_4_gram25_run : box12272_4_gram23_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172303210) = box12272_4_gram25_run0 :=
  box12272_4_gram25_run0_eq

def box12272_4_gram25 : Tree 12 := .close 6 0x716272a1a291923172303210
private theorem box12272_4_gram25_checked : box12272_4_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram25_run (by decide +kernel)

def box12272_4_gram23 : Tree 12 := .split 7 0x61a9a693a321a391a29192319310 1 2 (51086192344850) box12272_4_gram24 box12272_4_gram25
private theorem box12272_4_gram23_checked : box12272_4_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram23_run box12272_4_gram23_left_eq box12272_4_gram23_right_eq box12272_4_gram24_checked box12272_4_gram25_checked

private def box12272_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310))).map Grid.toRows)
private def box12272_4_gram26_run0 : Option (Grid 12) := box12272_4_gram26_run0Rows.map Grid.ofRows
private theorem box12272_4_gram26_run0_eq : (box12272_4_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310)) = box12272_4_gram26_run0 := by decide +kernel

private theorem box12272_4_gram26_run : box12272_4_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310) = box12272_4_gram26_run0 :=
  box12272_4_gram26_run0_eq

def box12272_4_gram26 : Tree 12 := .close 6 0x947697a174a1a79197319310
private theorem box12272_4_gram26_checked : box12272_4_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram26_run (by decide +kernel)

def box12272_4_gram22 : Tree 12 := .split 1 0x3210 0 9 (-71302725087324) box12272_4_gram23 box12272_4_gram26
private theorem box12272_4_gram22_checked : box12272_4_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram22_run box12272_4_gram22_left_eq box12272_4_gram22_right_eq box12272_4_gram23_checked box12272_4_gram26_checked

private def box12272_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram21_right.bind (run row12272Orientation.signs 21 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210))).map Grid.toRows)
private def box12272_4_gram27_run0 : Option (Grid 12) := box12272_4_gram27_run0Rows.map Grid.ofRows
private theorem box12272_4_gram27_run0_eq : (box12272_4_gram21_right.bind (run row12272Orientation.signs 21 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210)) = box12272_4_gram27_run0 := by decide +kernel

private theorem box12272_4_gram27_run : box12272_4_gram21_right.bind (run row12272Orientation.signs 21 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210) = box12272_4_gram27_run0 :=
  box12272_4_gram27_run0_eq

def box12272_4_gram27 : Tree 12 := .close 21 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210
private theorem box12272_4_gram27_checked : box12272_4_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram27_run (by decide +kernel)

def box12272_4_gram21 : Tree 12 := .split 14 0x619491a4a194a29191a4a194a34191a4a194a3914391937191a4a194 1 2 (84267444761791) box12272_4_gram22 box12272_4_gram27
private theorem box12272_4_gram21_checked : box12272_4_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box12272_4_gram21_run box12272_4_gram21_left_eq box12272_4_gram21_right_eq box12272_4_gram22_checked box12272_4_gram27_checked

def box12272_4_gram11 : Tree 12 := .split 0 0x0 1 9 (84267444761791) box12272_4_gram12 box12272_4_gram21
private theorem box12272_4_gram11_checked : box12272_4_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_4_gram11_run box12272_4_gram11_left_eq box12272_4_gram11_right_eq box12272_4_gram12_checked box12272_4_gram21_checked

def box12272_4_gram1 : Tree 12 := .split 0 0x0 0 9 (-114728718919259) box12272_4_gram2 box12272_4_gram11
private theorem box12272_4_gram1_checked : box12272_4_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram1_run box12272_4_gram1_left_eq box12272_4_gram1_right_eq box12272_4_gram2_checked box12272_4_gram11_checked

private theorem box12272_4_gram28_run : box12272_4_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_4_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_4_gram0_right

private def box12272_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_right 0 0 0 9 (58975256408481) false).map Grid.toRows)
private def box12272_4_gram28_left : Option (Grid 12) := box12272_4_gram28_leftRows.map Grid.ofRows
private theorem box12272_4_gram28_left_eq : splitChild? row12272Orientation.signs box12272_4_gram0_right 0 0 0 9 (58975256408481) false = box12272_4_gram28_left := by decide +kernel

private def box12272_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram0_right 0 0 0 9 (58975256408481) true).map Grid.toRows)
private def box12272_4_gram28_right : Option (Grid 12) := box12272_4_gram28_rightRows.map Grid.ofRows
private theorem box12272_4_gram28_right_eq : splitChild? row12272Orientation.signs box12272_4_gram0_right 0 0 0 9 (58975256408481) true = box12272_4_gram28_right := by decide +kernel

private theorem box12272_4_gram29_run : box12272_4_gram28_left.bind (run row12272Orientation.signs 0 0x0) = box12272_4_gram28_left :=
  run_from_zero row12272Orientation.signs 0 box12272_4_gram28_left

private def box12272_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram28_left 0 0 1 9 (84267444761791) false).map Grid.toRows)
private def box12272_4_gram29_left : Option (Grid 12) := box12272_4_gram29_leftRows.map Grid.ofRows
private theorem box12272_4_gram29_left_eq : splitChild? row12272Orientation.signs box12272_4_gram28_left 0 0 1 9 (84267444761791) false = box12272_4_gram29_left := by decide +kernel

private def box12272_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_4_gram28_left 0 0 1 9 (84267444761791) true).map Grid.toRows)
private def box12272_4_gram29_right : Option (Grid 12) := box12272_4_gram29_rightRows.map Grid.ofRows
private theorem box12272_4_gram29_right_eq : splitChild? row12272Orientation.signs box12272_4_gram28_left 0 0 1 9 (84267444761791) true = box12272_4_gram29_right := by decide +kernel

private def box12272_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310))).map Grid.toRows)
private def box12272_4_gram30_run0 : Option (Grid 12) := box12272_4_gram30_run0Rows.map Grid.ofRows
private theorem box12272_4_gram30_run0_eq : (box12272_4_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310)) = box12272_4_gram30_run0 := by decide +kernel

private theorem box12272_4_gram30_run : box12272_4_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310) = box12272_4_gram30_run0 :=
  box12272_4_gram30_run0_eq

def box12272_4_gram30 : Tree 12 := .close 9 0x804180314031819091808193439193719310
private theorem box12272_4_gram30_checked : box12272_4_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12272_4_gram30_run (by decide +kernel)

private def box12272_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram29_right.bind (run row12272Orientation.signs 11 0x4197749691a4a19497a174a1a7919731931091a4a194))).map Grid.toRows)
private def box12272_4_gram31_run0 : Option (Grid 12) := box12272_4_gram31_run0Rows.map Grid.ofRows
private theorem box12272_4_gram31_run0_eq : (box12272_4_gram29_right.bind (run row12272Orientation.signs 11 0x4197749691a4a19497a174a1a7919731931091a4a194)) = box12272_4_gram31_run0 := by decide +kernel

private theorem box12272_4_gram31_run : box12272_4_gram29_right.bind (run row12272Orientation.signs 11 0x4197749691a4a19497a174a1a7919731931091a4a194) = box12272_4_gram31_run0 :=
  box12272_4_gram31_run0_eq

def box12272_4_gram31 : Tree 12 := .close 11 0x4197749691a4a19497a174a1a7919731931091a4a194
private theorem box12272_4_gram31_checked : box12272_4_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram31_run (by decide +kernel)

def box12272_4_gram29 : Tree 12 := .split 0 0x0 1 9 (84267444761791) box12272_4_gram30 box12272_4_gram31
private theorem box12272_4_gram29_checked : box12272_4_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box12272_4_gram29_run box12272_4_gram29_left_eq box12272_4_gram29_right_eq box12272_4_gram30_checked box12272_4_gram31_checked

private def box12272_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_4_gram28_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380))).map Grid.toRows)
private def box12272_4_gram32_run0 : Option (Grid 12) := box12272_4_gram32_run0Rows.map Grid.ofRows
private theorem box12272_4_gram32_run0_eq : (box12272_4_gram28_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380)) = box12272_4_gram32_run0 := by decide +kernel

private theorem box12272_4_gram32_run : box12272_4_gram28_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380) = box12272_4_gram32_run0 :=
  box12272_4_gram32_run0_eq

def box12272_4_gram32 : Tree 12 := .close 10 0x3091937190319130931091a4a194917393109380
private theorem box12272_4_gram32_checked : box12272_4_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box12272_4_gram32_run (by decide +kernel)

def box12272_4_gram28 : Tree 12 := .split 0 0x0 0 9 (58975256408481) box12272_4_gram29 box12272_4_gram32
private theorem box12272_4_gram28_checked : box12272_4_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_4_gram28_run box12272_4_gram28_left_eq box12272_4_gram28_right_eq box12272_4_gram29_checked box12272_4_gram32_checked

def box12272_4_gram0 : Tree 12 := .split 15 0x2130321090412130321091a4a19421303210a2b591a4a041403121303210 0 9 (-27876731255389) box12272_4_gram1 box12272_4_gram28
private theorem box12272_4_gram0_checked : box12272_4_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_4_start = true :=
  Tree.checkToFrom_split_eq box12272_4_gram0_run box12272_4_gram0_left_eq box12272_4_gram0_right_eq box12272_4_gram1_checked box12272_4_gram28_checked

def box12272_4 : CoherenceTree 12 := .box box12272_4_gram0

theorem box12272_4_checked : box12272_4.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12272_4_gram0)
    box12272_4_start_eq box12272_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

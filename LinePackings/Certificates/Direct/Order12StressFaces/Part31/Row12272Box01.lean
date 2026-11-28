module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12272_1_start : Option (Grid 12) := box12272_1_startRows.map Grid.ofRows
private theorem box12272_1_start_eq : (some (angleStart row12272Pattern row12272Cuts (204157319045446, 204526754952379))) = box12272_1_start := by decide +kernel

private def box12272_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a194a04140312130))).map Grid.toRows)
private def box12272_1_gram0_run0 : Option (Grid 12) := box12272_1_gram0_run0Rows.map Grid.ofRows
private theorem box12272_1_gram0_run0_eq : (box12272_1_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a194a04140312130)) = box12272_1_gram0_run0 := by decide +kernel

private theorem box12272_1_gram0_run : box12272_1_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a194a04140312130) = box12272_1_gram0_run0 :=
  box12272_1_gram0_run0_eq

private def box12272_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_run0 0 0 0 9 (-30235441795150) false).map Grid.toRows)
private def box12272_1_gram0_left : Option (Grid 12) := box12272_1_gram0_leftRows.map Grid.ofRows
private theorem box12272_1_gram0_left_eq : splitChild? row12272Orientation.signs box12272_1_gram0_run0 0 0 0 9 (-30235441795150) false = box12272_1_gram0_left := by decide +kernel

private def box12272_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_run0 0 0 0 9 (-30235441795150) true).map Grid.toRows)
private def box12272_1_gram0_right : Option (Grid 12) := box12272_1_gram0_rightRows.map Grid.ofRows
private theorem box12272_1_gram0_right_eq : splitChild? row12272Orientation.signs box12272_1_gram0_run0 0 0 0 9 (-30235441795150) true = box12272_1_gram0_right := by decide +kernel

private theorem box12272_1_gram1_run : box12272_1_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram0_left

private def box12272_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_left 0 0 0 9 (-117381098373765) false).map Grid.toRows)
private def box12272_1_gram1_left : Option (Grid 12) := box12272_1_gram1_leftRows.map Grid.ofRows
private theorem box12272_1_gram1_left_eq : splitChild? row12272Orientation.signs box12272_1_gram0_left 0 0 0 9 (-117381098373765) false = box12272_1_gram1_left := by decide +kernel

private def box12272_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_left 0 0 0 9 (-117381098373765) true).map Grid.toRows)
private def box12272_1_gram1_right : Option (Grid 12) := box12272_1_gram1_rightRows.map Grid.ofRows
private theorem box12272_1_gram1_right_eq : splitChild? row12272Orientation.signs box12272_1_gram0_left 0 0 0 9 (-117381098373765) true = box12272_1_gram1_right := by decide +kernel

private theorem box12272_1_gram2_run : box12272_1_gram1_left.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram1_left :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram1_left

private def box12272_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram1_left 0 0 1 9 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram2_left : Option (Grid 12) := box12272_1_gram2_leftRows.map Grid.ofRows
private theorem box12272_1_gram2_left_eq : splitChild? row12272Orientation.signs box12272_1_gram1_left 0 0 1 9 (81845625570824) false = box12272_1_gram2_left := by decide +kernel

private def box12272_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram1_left 0 0 1 9 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram2_right : Option (Grid 12) := box12272_1_gram2_rightRows.map Grid.ofRows
private theorem box12272_1_gram2_right_eq : splitChild? row12272Orientation.signs box12272_1_gram1_left 0 0 1 9 (81845625570824) true = box12272_1_gram2_right := by decide +kernel

private def box12272_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram2_left.bind (run row12272Orientation.signs 2 0x61949310))).map Grid.toRows)
private def box12272_1_gram3_run0 : Option (Grid 12) := box12272_1_gram3_run0Rows.map Grid.ofRows
private theorem box12272_1_gram3_run0_eq : (box12272_1_gram2_left.bind (run row12272Orientation.signs 2 0x61949310)) = box12272_1_gram3_run0 := by decide +kernel

private theorem box12272_1_gram3_run : box12272_1_gram2_left.bind (run row12272Orientation.signs 2 0x61949310) = box12272_1_gram3_run0 :=
  box12272_1_gram3_run0_eq

private def box12272_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram3_run0 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram3_left : Option (Grid 12) := box12272_1_gram3_leftRows.map Grid.ofRows
private theorem box12272_1_gram3_left_eq : splitChild? row12272Orientation.signs box12272_1_gram3_run0 0 0 1 2 (81845625570824) false = box12272_1_gram3_left := by decide +kernel

private def box12272_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram3_run0 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram3_right : Option (Grid 12) := box12272_1_gram3_rightRows.map Grid.ofRows
private theorem box12272_1_gram3_right_eq : splitChild? row12272Orientation.signs box12272_1_gram3_run0 0 0 1 2 (81845625570824) true = box12272_1_gram3_right := by decide +kernel

private def box12272_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram3_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_1_gram4_run0 : Option (Grid 12) := box12272_1_gram4_run0Rows.map Grid.ofRows
private theorem box12272_1_gram4_run0_eq : (box12272_1_gram3_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_1_gram4_run0 := by decide +kernel

private theorem box12272_1_gram4_run : box12272_1_gram3_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_1_gram4_run0 :=
  box12272_1_gram4_run0_eq

private def box12272_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram4_run0 0 0 0 9 (-151205397651905) false).map Grid.toRows)
private def box12272_1_gram4_left : Option (Grid 12) := box12272_1_gram4_leftRows.map Grid.ofRows
private theorem box12272_1_gram4_left_eq : splitChild? row12272Orientation.signs box12272_1_gram4_run0 0 0 0 9 (-151205397651905) false = box12272_1_gram4_left := by decide +kernel

private def box12272_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram4_run0 0 0 0 9 (-151205397651905) true).map Grid.toRows)
private def box12272_1_gram4_right : Option (Grid 12) := box12272_1_gram4_rightRows.map Grid.ofRows
private theorem box12272_1_gram4_right_eq : splitChild? row12272Orientation.signs box12272_1_gram4_run0 0 0 0 9 (-151205397651905) true = box12272_1_gram4_right := by decide +kernel

private def box12272_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094))).map Grid.toRows)
private def box12272_1_gram5_run0 : Option (Grid 12) := box12272_1_gram5_run0Rows.map Grid.ofRows
private theorem box12272_1_gram5_run0_eq : (box12272_1_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094)) = box12272_1_gram5_run0 := by decide +kernel

private theorem box12272_1_gram5_run : box12272_1_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094) = box12272_1_gram5_run0 :=
  box12272_1_gram5_run0_eq

def box12272_1_gram5 : Tree 12 := .close 4 0x9062923193106094
private theorem box12272_1_gram5_checked : box12272_1_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram5_run (by decide +kernel)

private theorem box12272_1_gram6_run : box12272_1_gram4_right.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram4_right :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram4_right

private def box12272_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram4_right 0 0 1 9 (48263179900232) false).map Grid.toRows)
private def box12272_1_gram6_left : Option (Grid 12) := box12272_1_gram6_leftRows.map Grid.ofRows
private theorem box12272_1_gram6_left_eq : splitChild? row12272Orientation.signs box12272_1_gram4_right 0 0 1 9 (48263179900232) false = box12272_1_gram6_left := by decide +kernel

private def box12272_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram4_right 0 0 1 9 (48263179900232) true).map Grid.toRows)
private def box12272_1_gram6_right : Option (Grid 12) := box12272_1_gram6_rightRows.map Grid.ofRows
private theorem box12272_1_gram6_right_eq : splitChild? row12272Orientation.signs box12272_1_gram4_right 0 0 1 9 (48263179900232) true = box12272_1_gram6_right := by decide +kernel

private def box12272_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram6_left.bind (run row12272Orientation.signs 5 0x71627291976161949731))).map Grid.toRows)
private def box12272_1_gram7_run0 : Option (Grid 12) := box12272_1_gram7_run0Rows.map Grid.ofRows
private theorem box12272_1_gram7_run0_eq : (box12272_1_gram6_left.bind (run row12272Orientation.signs 5 0x71627291976161949731)) = box12272_1_gram7_run0 := by decide +kernel

private theorem box12272_1_gram7_run : box12272_1_gram6_left.bind (run row12272Orientation.signs 5 0x71627291976161949731) = box12272_1_gram7_run0 :=
  box12272_1_gram7_run0_eq

def box12272_1_gram7 : Tree 12 := .close 5 0x71627291976161949731
private theorem box12272_1_gram7_checked : box12272_1_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram7_run (by decide +kernel)

private def box12272_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram6_right.bind (run row12272Orientation.signs 16 0x917397a1a791a7219721726161a9a693a293a3917296a394a194439192319310))).map Grid.toRows)
private def box12272_1_gram8_run0 : Option (Grid 12) := box12272_1_gram8_run0Rows.map Grid.ofRows
private theorem box12272_1_gram8_run0_eq : (box12272_1_gram6_right.bind (run row12272Orientation.signs 16 0x917397a1a791a7219721726161a9a693a293a3917296a394a194439192319310)) = box12272_1_gram8_run0 := by decide +kernel

private theorem box12272_1_gram8_run : box12272_1_gram6_right.bind (run row12272Orientation.signs 16 0x917397a1a791a7219721726161a9a693a293a3917296a394a194439192319310) = box12272_1_gram8_run0 :=
  box12272_1_gram8_run0_eq

def box12272_1_gram8 : Tree 12 := .close 16 0x917397a1a791a7219721726161a9a693a293a3917296a394a194439192319310
private theorem box12272_1_gram8_checked : box12272_1_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram8_run (by decide +kernel)

def box12272_1_gram6 : Tree 12 := .split 0 0x0 1 9 (48263179900232) box12272_1_gram7 box12272_1_gram8
private theorem box12272_1_gram6_checked : box12272_1_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_1_gram6_run box12272_1_gram6_left_eq box12272_1_gram6_right_eq box12272_1_gram7_checked box12272_1_gram8_checked

def box12272_1_gram4 : Tree 12 := .split 2 0x61203210 0 9 (-151205397651905) box12272_1_gram5 box12272_1_gram6
private theorem box12272_1_gram4_checked : box12272_1_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram4_run box12272_1_gram4_left_eq box12272_1_gram4_right_eq box12272_1_gram5_checked box12272_1_gram6_checked

private def box12272_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box12272_1_gram9_run0 : Option (Grid 12) := box12272_1_gram9_run0Rows.map Grid.ofRows
private theorem box12272_1_gram9_run0_eq : (box12272_1_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210)) = box12272_1_gram9_run0 := by decide +kernel

private theorem box12272_1_gram9_run : box12272_1_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210) = box12272_1_gram9_run0 :=
  box12272_1_gram9_run0_eq

def box12272_1_gram9 : Tree 12 := .close 5 0x90626032923121303210
private theorem box12272_1_gram9_checked : box12272_1_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram9_run (by decide +kernel)

def box12272_1_gram3 : Tree 12 := .split 2 0x61949310 1 2 (81845625570824) box12272_1_gram4 box12272_1_gram9
private theorem box12272_1_gram3_checked : box12272_1_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram3_run box12272_1_gram3_left_eq box12272_1_gram3_right_eq box12272_1_gram4_checked box12272_1_gram9_checked

private def box12272_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a940a9a0966091a671a731619061a96394a194a693a093a3914391637190316190931061a991a4a194a693a3919031931091a4a394a194619491a4a194439190319310))).map Grid.toRows)
private def box12272_1_gram10_run0 : Option (Grid 12) := box12272_1_gram10_run0Rows.map Grid.ofRows
private theorem box12272_1_gram10_run0_eq : (box12272_1_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a940a9a0966091a671a731619061a96394a194a693a093a3914391637190316190931061a991a4a194a693a3919031931091a4a394a194619491a4a194439190319310)) = box12272_1_gram10_run0 := by decide +kernel

private def box12272_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram10_run0.bind (run row12272Orientation.signs 7 0x316063406130632061a960a940a9))).map Grid.toRows)
private def box12272_1_gram10_run32 : Option (Grid 12) := box12272_1_gram10_run32Rows.map Grid.ofRows
private theorem box12272_1_gram10_run32_eq : (box12272_1_gram10_run0.bind (run row12272Orientation.signs 7 0x316063406130632061a960a940a9)) = box12272_1_gram10_run32 := by decide +kernel

private theorem box12272_1_gram10_run : box12272_1_gram2_right.bind (run row12272Orientation.signs 39 0x316063406130632061a960a940a9a0966091a671a731619061a96394a194a693a093a3914391637190316190931061a991a4a194a693a3919031931091a4a394a194619491a4a194439190319310) = box12272_1_gram10_run32 :=
  run_from_eq row12272Orientation.signs 32 7 0x316063406130632061a960a940a9a0966091a671a731619061a96394a194a693a093a3914391637190316190931061a991a4a194a693a3919031931091a4a394a194619491a4a194439190319310 box12272_1_gram10_run0_eq (box12272_1_gram10_run32_eq)

def box12272_1_gram10 : Tree 12 := .close 39 0x316063406130632061a960a940a9a0966091a671a731619061a96394a194a693a093a3914391637190316190931061a991a4a194a693a3919031931091a4a394a194619491a4a194439190319310
private theorem box12272_1_gram10_checked : box12272_1_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram10_run (by decide +kernel)

def box12272_1_gram2 : Tree 12 := .split 0 0x0 1 9 (81845625570824) box12272_1_gram3 box12272_1_gram10
private theorem box12272_1_gram2_checked : box12272_1_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram2_run box12272_1_gram2_left_eq box12272_1_gram2_right_eq box12272_1_gram3_checked box12272_1_gram10_checked

private theorem box12272_1_gram11_run : box12272_1_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram1_right

private def box12272_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram1_right 0 0 1 9 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram11_left : Option (Grid 12) := box12272_1_gram11_leftRows.map Grid.ofRows
private theorem box12272_1_gram11_left_eq : splitChild? row12272Orientation.signs box12272_1_gram1_right 0 0 1 9 (81845625570824) false = box12272_1_gram11_left := by decide +kernel

private def box12272_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram1_right 0 0 1 9 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram11_right : Option (Grid 12) := box12272_1_gram11_rightRows.map Grid.ofRows
private theorem box12272_1_gram11_right_eq : splitChild? row12272Orientation.signs box12272_1_gram1_right 0 0 1 9 (81845625570824) true = box12272_1_gram11_right := by decide +kernel

private def box12272_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram11_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371))).map Grid.toRows)
private def box12272_1_gram12_run0 : Option (Grid 12) := box12272_1_gram12_run0Rows.map Grid.ofRows
private theorem box12272_1_gram12_run0_eq : (box12272_1_gram11_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371)) = box12272_1_gram12_run0 := by decide +kernel

private theorem box12272_1_gram12_run : box12272_1_gram11_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371) = box12272_1_gram12_run0 :=
  box12272_1_gram12_run0_eq

private def box12272_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram12_run0 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram12_left : Option (Grid 12) := box12272_1_gram12_leftRows.map Grid.ofRows
private theorem box12272_1_gram12_left_eq : splitChild? row12272Orientation.signs box12272_1_gram12_run0 0 0 1 2 (81845625570824) false = box12272_1_gram12_left := by decide +kernel

private def box12272_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram12_run0 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram12_right : Option (Grid 12) := box12272_1_gram12_rightRows.map Grid.ofRows
private theorem box12272_1_gram12_right_eq : splitChild? row12272Orientation.signs box12272_1_gram12_run0 0 0 1 2 (81845625570824) true = box12272_1_gram12_right := by decide +kernel

private def box12272_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram12_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_1_gram13_run0 : Option (Grid 12) := box12272_1_gram13_run0Rows.map Grid.ofRows
private theorem box12272_1_gram13_run0_eq : (box12272_1_gram12_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_1_gram13_run0 := by decide +kernel

private theorem box12272_1_gram13_run : box12272_1_gram12_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_1_gram13_run0 :=
  box12272_1_gram13_run0_eq

private def box12272_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram13_run0 0 0 0 9 (-73808270084458) false).map Grid.toRows)
private def box12272_1_gram13_left : Option (Grid 12) := box12272_1_gram13_leftRows.map Grid.ofRows
private theorem box12272_1_gram13_left_eq : splitChild? row12272Orientation.signs box12272_1_gram13_run0 0 0 0 9 (-73808270084458) false = box12272_1_gram13_left := by decide +kernel

private def box12272_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram13_run0 0 0 0 9 (-73808270084458) true).map Grid.toRows)
private def box12272_1_gram13_right : Option (Grid 12) := box12272_1_gram13_rightRows.map Grid.ofRows
private theorem box12272_1_gram13_right_eq : splitChild? row12272Orientation.signs box12272_1_gram13_run0 0 0 0 9 (-73808270084458) true = box12272_1_gram13_right := by decide +kernel

private theorem box12272_1_gram14_run : box12272_1_gram13_left.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram13_left :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram13_left

private def box12272_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram13_left 0 0 1 9 (48263179900232) false).map Grid.toRows)
private def box12272_1_gram14_left : Option (Grid 12) := box12272_1_gram14_leftRows.map Grid.ofRows
private theorem box12272_1_gram14_left_eq : splitChild? row12272Orientation.signs box12272_1_gram13_left 0 0 1 9 (48263179900232) false = box12272_1_gram14_left := by decide +kernel

private def box12272_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram13_left 0 0 1 9 (48263179900232) true).map Grid.toRows)
private def box12272_1_gram14_right : Option (Grid 12) := box12272_1_gram14_rightRows.map Grid.ofRows
private theorem box12272_1_gram14_right_eq : splitChild? row12272Orientation.signs box12272_1_gram13_left 0 0 1 9 (48263179900232) true = box12272_1_gram14_right := by decide +kernel

private def box12272_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram14_left.bind (run row12272Orientation.signs 5 0x21766194729197319310))).map Grid.toRows)
private def box12272_1_gram15_run0 : Option (Grid 12) := box12272_1_gram15_run0Rows.map Grid.ofRows
private theorem box12272_1_gram15_run0_eq : (box12272_1_gram14_left.bind (run row12272Orientation.signs 5 0x21766194729197319310)) = box12272_1_gram15_run0 := by decide +kernel

private theorem box12272_1_gram15_run : box12272_1_gram14_left.bind (run row12272Orientation.signs 5 0x21766194729197319310) = box12272_1_gram15_run0 :=
  box12272_1_gram15_run0_eq

def box12272_1_gram15 : Tree 12 := .close 5 0x21766194729197319310
private theorem box12272_1_gram15_checked : box12272_1_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram15_run (by decide +kernel)

private def box12272_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram14_right.bind (run row12272Orientation.signs 1 0xa194))).map Grid.toRows)
private def box12272_1_gram16_run0 : Option (Grid 12) := box12272_1_gram16_run0Rows.map Grid.ofRows
private theorem box12272_1_gram16_run0_eq : (box12272_1_gram14_right.bind (run row12272Orientation.signs 1 0xa194)) = box12272_1_gram16_run0 := by decide +kernel

private theorem box12272_1_gram16_run : box12272_1_gram14_right.bind (run row12272Orientation.signs 1 0xa194) = box12272_1_gram16_run0 :=
  box12272_1_gram16_run0_eq

private def box12272_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram16_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box12272_1_gram16_left : Option (Grid 12) := box12272_1_gram16_leftRows.map Grid.ofRows
private theorem box12272_1_gram16_left_eq : splitChild? row12272Orientation.signs box12272_1_gram16_run0 0 0 1 2 (48263179900232) false = box12272_1_gram16_left := by decide +kernel

private def box12272_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram16_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box12272_1_gram16_right : Option (Grid 12) := box12272_1_gram16_rightRows.map Grid.ofRows
private theorem box12272_1_gram16_right_eq : splitChild? row12272Orientation.signs box12272_1_gram16_run0 0 0 1 2 (48263179900232) true = box12272_1_gram16_right := by decide +kernel

private def box12272_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram16_left.bind (run row12272Orientation.signs 8 0x71a991a7a79697a1a791973193213210))).map Grid.toRows)
private def box12272_1_gram17_run0 : Option (Grid 12) := box12272_1_gram17_run0Rows.map Grid.ofRows
private theorem box12272_1_gram17_run0_eq : (box12272_1_gram16_left.bind (run row12272Orientation.signs 8 0x71a991a7a79697a1a791973193213210)) = box12272_1_gram17_run0 := by decide +kernel

private theorem box12272_1_gram17_run : box12272_1_gram16_left.bind (run row12272Orientation.signs 8 0x71a991a7a79697a1a791973193213210) = box12272_1_gram17_run0 :=
  box12272_1_gram17_run0_eq

def box12272_1_gram17 : Tree 12 := .close 8 0x71a991a7a79697a1a791973193213210
private theorem box12272_1_gram17_checked : box12272_1_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram17_run (by decide +kernel)

private def box12272_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram16_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210))).map Grid.toRows)
private def box12272_1_gram18_run0 : Option (Grid 12) := box12272_1_gram18_run0Rows.map Grid.ofRows
private theorem box12272_1_gram18_run0_eq : (box12272_1_gram16_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210)) = box12272_1_gram18_run0 := by decide +kernel

private theorem box12272_1_gram18_run : box12272_1_gram16_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210) = box12272_1_gram18_run0 :=
  box12272_1_gram18_run0_eq

def box12272_1_gram18 : Tree 12 := .close 8 0x90212190912092109062603292313210
private theorem box12272_1_gram18_checked : box12272_1_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram18_run (by decide +kernel)

def box12272_1_gram16 : Tree 12 := .split 1 0xa194 1 2 (48263179900232) box12272_1_gram17 box12272_1_gram18
private theorem box12272_1_gram16_checked : box12272_1_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12272_1_gram16_run box12272_1_gram16_left_eq box12272_1_gram16_right_eq box12272_1_gram17_checked box12272_1_gram18_checked

def box12272_1_gram14 : Tree 12 := .split 0 0x0 1 9 (48263179900232) box12272_1_gram15 box12272_1_gram16
private theorem box12272_1_gram14_checked : box12272_1_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram14_run box12272_1_gram14_left_eq box12272_1_gram14_right_eq box12272_1_gram15_checked box12272_1_gram16_checked

private def box12272_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram13_right.bind (run row12272Orientation.signs 32 0x421021974097749672967094976497a1a79192717261423140317490a1407430431042107296a09470919271a0419041743140314310729692714031749672964391927197319310))).map Grid.toRows)
private def box12272_1_gram19_run0 : Option (Grid 12) := box12272_1_gram19_run0Rows.map Grid.ofRows
private theorem box12272_1_gram19_run0_eq : (box12272_1_gram13_right.bind (run row12272Orientation.signs 32 0x421021974097749672967094976497a1a79192717261423140317490a1407430431042107296a09470919271a0419041743140314310729692714031749672964391927197319310)) = box12272_1_gram19_run0 := by decide +kernel

private def box12272_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram19_run0.bind (run row12272Orientation.signs 4 0x4210219740977496))).map Grid.toRows)
private def box12272_1_gram19_run32 : Option (Grid 12) := box12272_1_gram19_run32Rows.map Grid.ofRows
private theorem box12272_1_gram19_run32_eq : (box12272_1_gram19_run0.bind (run row12272Orientation.signs 4 0x4210219740977496)) = box12272_1_gram19_run32 := by decide +kernel

private theorem box12272_1_gram19_run : box12272_1_gram13_right.bind (run row12272Orientation.signs 36 0x421021974097749672967094976497a1a79192717261423140317490a1407430431042107296a09470919271a0419041743140314310729692714031749672964391927197319310) = box12272_1_gram19_run32 :=
  run_from_eq row12272Orientation.signs 32 4 0x421021974097749672967094976497a1a79192717261423140317490a1407430431042107296a09470919271a0419041743140314310729692714031749672964391927197319310 box12272_1_gram19_run0_eq (box12272_1_gram19_run32_eq)

def box12272_1_gram19 : Tree 12 := .close 36 0x421021974097749672967094976497a1a79192717261423140317490a1407430431042107296a09470919271a0419041743140314310729692714031749672964391927197319310
private theorem box12272_1_gram19_checked : box12272_1_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram19_run (by decide +kernel)

def box12272_1_gram13 : Tree 12 := .split 2 0x61203210 0 9 (-73808270084458) box12272_1_gram14 box12272_1_gram19
private theorem box12272_1_gram13_checked : box12272_1_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram13_run box12272_1_gram13_left_eq box12272_1_gram13_right_eq box12272_1_gram14_checked box12272_1_gram19_checked

private def box12272_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram12_right.bind (run row12272Orientation.signs 24 0x943193214321213093103210426391629062603263214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_1_gram20_run0 : Option (Grid 12) := box12272_1_gram20_run0Rows.map Grid.ofRows
private theorem box12272_1_gram20_run0_eq : (box12272_1_gram12_right.bind (run row12272Orientation.signs 24 0x943193214321213093103210426391629062603263214321213061204310321060324291923140312130431042103210)) = box12272_1_gram20_run0 := by decide +kernel

private theorem box12272_1_gram20_run : box12272_1_gram12_right.bind (run row12272Orientation.signs 24 0x943193214321213093103210426391629062603263214321213061204310321060324291923140312130431042103210) = box12272_1_gram20_run0 :=
  box12272_1_gram20_run0_eq

def box12272_1_gram20 : Tree 12 := .close 24 0x943193214321213093103210426391629062603263214321213061204310321060324291923140312130431042103210
private theorem box12272_1_gram20_checked : box12272_1_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram20_run (by decide +kernel)

def box12272_1_gram12 : Tree 12 := .split 9 0x40314310403143104031a194619443919371 1 2 (81845625570824) box12272_1_gram13 box12272_1_gram20
private theorem box12272_1_gram12_checked : box12272_1_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram12_run box12272_1_gram12_left_eq box12272_1_gram12_right_eq box12272_1_gram13_checked box12272_1_gram20_checked

private def box12272_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram11_right.bind (run row12272Orientation.signs 15 0x619491a4a194a29191a4a19491a4a194a34191a4a1944391937191a4a194))).map Grid.toRows)
private def box12272_1_gram21_run0 : Option (Grid 12) := box12272_1_gram21_run0Rows.map Grid.ofRows
private theorem box12272_1_gram21_run0_eq : (box12272_1_gram11_right.bind (run row12272Orientation.signs 15 0x619491a4a194a29191a4a19491a4a194a34191a4a1944391937191a4a194)) = box12272_1_gram21_run0 := by decide +kernel

private theorem box12272_1_gram21_run : box12272_1_gram11_right.bind (run row12272Orientation.signs 15 0x619491a4a194a29191a4a19491a4a194a34191a4a1944391937191a4a194) = box12272_1_gram21_run0 :=
  box12272_1_gram21_run0_eq

private def box12272_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram21_run0 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram21_left : Option (Grid 12) := box12272_1_gram21_leftRows.map Grid.ofRows
private theorem box12272_1_gram21_left_eq : splitChild? row12272Orientation.signs box12272_1_gram21_run0 0 0 1 2 (81845625570824) false = box12272_1_gram21_left := by decide +kernel

private def box12272_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram21_run0 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram21_right : Option (Grid 12) := box12272_1_gram21_rightRows.map Grid.ofRows
private theorem box12272_1_gram21_right_eq : splitChild? row12272Orientation.signs box12272_1_gram21_run0 0 0 1 2 (81845625570824) true = box12272_1_gram21_right := by decide +kernel

private def box12272_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram21_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_1_gram22_run0 : Option (Grid 12) := box12272_1_gram22_run0Rows.map Grid.ofRows
private theorem box12272_1_gram22_run0_eq : (box12272_1_gram21_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_1_gram22_run0 := by decide +kernel

private theorem box12272_1_gram22_run : box12272_1_gram21_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_1_gram22_run0 :=
  box12272_1_gram22_run0_eq

private def box12272_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram22_run0 0 0 0 9 (-73808270084458) false).map Grid.toRows)
private def box12272_1_gram22_left : Option (Grid 12) := box12272_1_gram22_leftRows.map Grid.ofRows
private theorem box12272_1_gram22_left_eq : splitChild? row12272Orientation.signs box12272_1_gram22_run0 0 0 0 9 (-73808270084458) false = box12272_1_gram22_left := by decide +kernel

private def box12272_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram22_run0 0 0 0 9 (-73808270084458) true).map Grid.toRows)
private def box12272_1_gram22_right : Option (Grid 12) := box12272_1_gram22_rightRows.map Grid.ofRows
private theorem box12272_1_gram22_right_eq : splitChild? row12272Orientation.signs box12272_1_gram22_run0 0 0 0 9 (-73808270084458) true = box12272_1_gram22_right := by decide +kernel

private def box12272_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310))).map Grid.toRows)
private def box12272_1_gram23_run0 : Option (Grid 12) := box12272_1_gram23_run0Rows.map Grid.ofRows
private theorem box12272_1_gram23_run0_eq : (box12272_1_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310)) = box12272_1_gram23_run0 := by decide +kernel

private theorem box12272_1_gram23_run : box12272_1_gram22_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310) = box12272_1_gram23_run0 :=
  box12272_1_gram23_run0_eq

private def box12272_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram23_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box12272_1_gram23_left : Option (Grid 12) := box12272_1_gram23_leftRows.map Grid.ofRows
private theorem box12272_1_gram23_left_eq : splitChild? row12272Orientation.signs box12272_1_gram23_run0 0 0 1 2 (48263179900232) false = box12272_1_gram23_left := by decide +kernel

private def box12272_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram23_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box12272_1_gram23_right : Option (Grid 12) := box12272_1_gram23_rightRows.map Grid.ofRows
private theorem box12272_1_gram23_right_eq : splitChild? row12272Orientation.signs box12272_1_gram23_run0 0 0 1 2 (48263179900232) true = box12272_1_gram23_right := by decide +kernel

private def box12272_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram23_left.bind (run row12272Orientation.signs 8 0x803282a132a1a391a291923193213210))).map Grid.toRows)
private def box12272_1_gram24_run0 : Option (Grid 12) := box12272_1_gram24_run0Rows.map Grid.ofRows
private theorem box12272_1_gram24_run0_eq : (box12272_1_gram23_left.bind (run row12272Orientation.signs 8 0x803282a132a1a391a291923193213210)) = box12272_1_gram24_run0 := by decide +kernel

private theorem box12272_1_gram24_run : box12272_1_gram23_left.bind (run row12272Orientation.signs 8 0x803282a132a1a391a291923193213210) = box12272_1_gram24_run0 :=
  box12272_1_gram24_run0_eq

def box12272_1_gram24 : Tree 12 := .close 8 0x803282a132a1a391a291923193213210
private theorem box12272_1_gram24_checked : box12272_1_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram24_run (by decide +kernel)

private def box12272_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram23_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210))).map Grid.toRows)
private def box12272_1_gram25_run0 : Option (Grid 12) := box12272_1_gram25_run0Rows.map Grid.ofRows
private theorem box12272_1_gram25_run0_eq : (box12272_1_gram23_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210)) = box12272_1_gram25_run0 := by decide +kernel

private theorem box12272_1_gram25_run : box12272_1_gram23_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210) = box12272_1_gram25_run0 :=
  box12272_1_gram25_run0_eq

def box12272_1_gram25 : Tree 12 := .close 5 0x716272a1a29192313210
private theorem box12272_1_gram25_checked : box12272_1_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram25_run (by decide +kernel)

def box12272_1_gram23 : Tree 12 := .split 7 0x61a9a693a321a391a29192319310 1 2 (48263179900232) box12272_1_gram24 box12272_1_gram25
private theorem box12272_1_gram23_checked : box12272_1_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram23_run box12272_1_gram23_left_eq box12272_1_gram23_right_eq box12272_1_gram24_checked box12272_1_gram25_checked

private def box12272_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310))).map Grid.toRows)
private def box12272_1_gram26_run0 : Option (Grid 12) := box12272_1_gram26_run0Rows.map Grid.ofRows
private theorem box12272_1_gram26_run0_eq : (box12272_1_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310)) = box12272_1_gram26_run0 := by decide +kernel

private theorem box12272_1_gram26_run : box12272_1_gram22_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310) = box12272_1_gram26_run0 :=
  box12272_1_gram26_run0_eq

def box12272_1_gram26 : Tree 12 := .close 6 0x947697a174a1a79197319310
private theorem box12272_1_gram26_checked : box12272_1_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram26_run (by decide +kernel)

def box12272_1_gram22 : Tree 12 := .split 1 0x3210 0 9 (-73808270084458) box12272_1_gram23 box12272_1_gram26
private theorem box12272_1_gram22_checked : box12272_1_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram22_run box12272_1_gram22_left_eq box12272_1_gram22_right_eq box12272_1_gram23_checked box12272_1_gram26_checked

private def box12272_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram21_right.bind (run row12272Orientation.signs 15 0x72a1a2919261726121306120321061a9a296a69360329231a32121303210))).map Grid.toRows)
private def box12272_1_gram27_run0 : Option (Grid 12) := box12272_1_gram27_run0Rows.map Grid.ofRows
private theorem box12272_1_gram27_run0_eq : (box12272_1_gram21_right.bind (run row12272Orientation.signs 15 0x72a1a2919261726121306120321061a9a296a69360329231a32121303210)) = box12272_1_gram27_run0 := by decide +kernel

private theorem box12272_1_gram27_run : box12272_1_gram21_right.bind (run row12272Orientation.signs 15 0x72a1a2919261726121306120321061a9a296a69360329231a32121303210) = box12272_1_gram27_run0 :=
  box12272_1_gram27_run0_eq

def box12272_1_gram27 : Tree 12 := .close 15 0x72a1a2919261726121306120321061a9a296a69360329231a32121303210
private theorem box12272_1_gram27_checked : box12272_1_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram27_run (by decide +kernel)

def box12272_1_gram21 : Tree 12 := .split 15 0x619491a4a194a29191a4a19491a4a194a34191a4a1944391937191a4a194 1 2 (81845625570824) box12272_1_gram22 box12272_1_gram27
private theorem box12272_1_gram21_checked : box12272_1_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box12272_1_gram21_run box12272_1_gram21_left_eq box12272_1_gram21_right_eq box12272_1_gram22_checked box12272_1_gram27_checked

def box12272_1_gram11 : Tree 12 := .split 0 0x0 1 9 (81845625570824) box12272_1_gram12 box12272_1_gram21
private theorem box12272_1_gram11_checked : box12272_1_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_1_gram11_run box12272_1_gram11_left_eq box12272_1_gram11_right_eq box12272_1_gram12_checked box12272_1_gram21_checked

def box12272_1_gram1 : Tree 12 := .split 0 0x0 0 9 (-117381098373765) box12272_1_gram2 box12272_1_gram11
private theorem box12272_1_gram1_checked : box12272_1_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram1_run box12272_1_gram1_left_eq box12272_1_gram1_right_eq box12272_1_gram2_checked box12272_1_gram11_checked

private theorem box12272_1_gram28_run : box12272_1_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram0_right

private def box12272_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_right 0 0 0 9 (56910214783464) false).map Grid.toRows)
private def box12272_1_gram28_left : Option (Grid 12) := box12272_1_gram28_leftRows.map Grid.ofRows
private theorem box12272_1_gram28_left_eq : splitChild? row12272Orientation.signs box12272_1_gram0_right 0 0 0 9 (56910214783464) false = box12272_1_gram28_left := by decide +kernel

private def box12272_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram0_right 0 0 0 9 (56910214783464) true).map Grid.toRows)
private def box12272_1_gram28_right : Option (Grid 12) := box12272_1_gram28_rightRows.map Grid.ofRows
private theorem box12272_1_gram28_right_eq : splitChild? row12272Orientation.signs box12272_1_gram0_right 0 0 0 9 (56910214783464) true = box12272_1_gram28_right := by decide +kernel

private theorem box12272_1_gram29_run : box12272_1_gram28_left.bind (run row12272Orientation.signs 0 0x0) = box12272_1_gram28_left :=
  run_from_zero row12272Orientation.signs 0 box12272_1_gram28_left

private def box12272_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram28_left 0 0 1 9 (81845625570824) false).map Grid.toRows)
private def box12272_1_gram29_left : Option (Grid 12) := box12272_1_gram29_leftRows.map Grid.ofRows
private theorem box12272_1_gram29_left_eq : splitChild? row12272Orientation.signs box12272_1_gram28_left 0 0 1 9 (81845625570824) false = box12272_1_gram29_left := by decide +kernel

private def box12272_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_1_gram28_left 0 0 1 9 (81845625570824) true).map Grid.toRows)
private def box12272_1_gram29_right : Option (Grid 12) := box12272_1_gram29_rightRows.map Grid.ofRows
private theorem box12272_1_gram29_right_eq : splitChild? row12272Orientation.signs box12272_1_gram28_left 0 0 1 9 (81845625570824) true = box12272_1_gram29_right := by decide +kernel

private def box12272_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310))).map Grid.toRows)
private def box12272_1_gram30_run0 : Option (Grid 12) := box12272_1_gram30_run0Rows.map Grid.ofRows
private theorem box12272_1_gram30_run0_eq : (box12272_1_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310)) = box12272_1_gram30_run0 := by decide +kernel

private theorem box12272_1_gram30_run : box12272_1_gram29_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310) = box12272_1_gram30_run0 :=
  box12272_1_gram30_run0_eq

def box12272_1_gram30 : Tree 12 := .close 9 0x804180314031819091808193439193719310
private theorem box12272_1_gram30_checked : box12272_1_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box12272_1_gram30_run (by decide +kernel)

private def box12272_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram29_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194))).map Grid.toRows)
private def box12272_1_gram31_run0 : Option (Grid 12) := box12272_1_gram31_run0Rows.map Grid.ofRows
private theorem box12272_1_gram31_run0_eq : (box12272_1_gram29_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194)) = box12272_1_gram31_run0 := by decide +kernel

private theorem box12272_1_gram31_run : box12272_1_gram29_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194) = box12272_1_gram31_run0 :=
  box12272_1_gram31_run0_eq

def box12272_1_gram31 : Tree 12 := .close 9 0x4197749697a174a1a7919731931091a4a194
private theorem box12272_1_gram31_checked : box12272_1_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram31_run (by decide +kernel)

def box12272_1_gram29 : Tree 12 := .split 0 0x0 1 9 (81845625570824) box12272_1_gram30 box12272_1_gram31
private theorem box12272_1_gram29_checked : box12272_1_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box12272_1_gram29_run box12272_1_gram29_left_eq box12272_1_gram29_right_eq box12272_1_gram30_checked box12272_1_gram31_checked

private def box12272_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_1_gram28_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380))).map Grid.toRows)
private def box12272_1_gram32_run0 : Option (Grid 12) := box12272_1_gram32_run0Rows.map Grid.ofRows
private theorem box12272_1_gram32_run0_eq : (box12272_1_gram28_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380)) = box12272_1_gram32_run0 := by decide +kernel

private theorem box12272_1_gram32_run : box12272_1_gram28_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380) = box12272_1_gram32_run0 :=
  box12272_1_gram32_run0_eq

def box12272_1_gram32 : Tree 12 := .close 9 0x309193719031913091a4a194917393109380
private theorem box12272_1_gram32_checked : box12272_1_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box12272_1_gram32_run (by decide +kernel)

def box12272_1_gram28 : Tree 12 := .split 0 0x0 0 9 (56910214783464) box12272_1_gram29 box12272_1_gram32
private theorem box12272_1_gram28_checked : box12272_1_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_1_gram28_run box12272_1_gram28_left_eq box12272_1_gram28_right_eq box12272_1_gram29_checked box12272_1_gram32_checked

def box12272_1_gram0 : Tree 12 := .split 13 0x90412130321091a4a19421303210a2b591a4a194a04140312130 0 9 (-30235441795150) box12272_1_gram1 box12272_1_gram28
private theorem box12272_1_gram0_checked : box12272_1_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_1_start = true :=
  Tree.checkToFrom_split_eq box12272_1_gram0_run box12272_1_gram0_left_eq box12272_1_gram0_right_eq box12272_1_gram1_checked box12272_1_gram28_checked

def box12272_1 : CoherenceTree 12 := .box box12272_1_gram0

theorem box12272_1_checked : box12272_1.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12272_1_gram0)
    box12272_1_start_eq box12272_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

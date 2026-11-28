module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

/-! # Gram checks for row 5674 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_1_gram2_run : box5674_1_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram1_left

private def box5674_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram1_left 0 0 3 9 (-130982063412074) false).map Grid.toRows)
private def box5674_1_gram2_left : Option (Grid 12) := box5674_1_gram2_leftRows.map Grid.ofRows
private theorem box5674_1_gram2_left_eq : splitChild? row5674Orientation.signs box5674_1_gram1_left 0 0 3 9 (-130982063412074) false = box5674_1_gram2_left := by decide +kernel

private def box5674_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram1_left 0 0 3 9 (-130982063412074) true).map Grid.toRows)
private def box5674_1_gram2_right : Option (Grid 12) := box5674_1_gram2_rightRows.map Grid.ofRows
private theorem box5674_1_gram2_right_eq : splitChild? row5674Orientation.signs box5674_1_gram1_left 0 0 3 9 (-130982063412074) true = box5674_1_gram2_right := by decide +kernel

private theorem box5674_1_gram3_run : box5674_1_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram2_left

private def box5674_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram2_left 0 0 7 9 (-157065249771695) false).map Grid.toRows)
private def box5674_1_gram3_left : Option (Grid 12) := box5674_1_gram3_leftRows.map Grid.ofRows
private theorem box5674_1_gram3_left_eq : splitChild? row5674Orientation.signs box5674_1_gram2_left 0 0 7 9 (-157065249771695) false = box5674_1_gram3_left := by decide +kernel

private def box5674_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram2_left 0 0 7 9 (-157065249771695) true).map Grid.toRows)
private def box5674_1_gram3_right : Option (Grid 12) := box5674_1_gram3_rightRows.map Grid.ofRows
private theorem box5674_1_gram3_right_eq : splitChild? row5674Orientation.signs box5674_1_gram2_left 0 0 7 9 (-157065249771695) true = box5674_1_gram3_right := by decide +kernel

private theorem box5674_1_gram4_run : box5674_1_gram3_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram3_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram3_left

private def box5674_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram3_left 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5674_1_gram4_left : Option (Grid 12) := box5674_1_gram4_leftRows.map Grid.ofRows
private theorem box5674_1_gram4_left_eq : splitChild? row5674Orientation.signs box5674_1_gram3_left 0 0 1 9 (59612430392620) false = box5674_1_gram4_left := by decide +kernel

private def box5674_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram3_left 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5674_1_gram4_right : Option (Grid 12) := box5674_1_gram4_rightRows.map Grid.ofRows
private theorem box5674_1_gram4_right_eq : splitChild? row5674Orientation.signs box5674_1_gram3_left 0 0 1 9 (59612430392620) true = box5674_1_gram4_right := by decide +kernel

private def box5674_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram4_left.bind (run row5674Orientation.signs 7 0x80417231403172a9719443919261))).map Grid.toRows)
private def box5674_1_gram5_run0 : Option (Grid 12) := box5674_1_gram5_run0Rows.map Grid.ofRows
private theorem box5674_1_gram5_run0_eq : (box5674_1_gram4_left.bind (run row5674Orientation.signs 7 0x80417231403172a9719443919261)) = box5674_1_gram5_run0 := by decide +kernel

private theorem box5674_1_gram5_run : box5674_1_gram4_left.bind (run row5674Orientation.signs 7 0x80417231403172a9719443919261) = box5674_1_gram5_run0 :=
  box5674_1_gram5_run0_eq

private def box5674_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram5_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5674_1_gram5_left : Option (Grid 12) := box5674_1_gram5_leftRows.map Grid.ofRows
private theorem box5674_1_gram5_left_eq : splitChild? row5674Orientation.signs box5674_1_gram5_run0 0 0 3 9 (-167754409182227) false = box5674_1_gram5_left := by decide +kernel

private def box5674_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram5_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5674_1_gram5_right : Option (Grid 12) := box5674_1_gram5_rightRows.map Grid.ofRows
private theorem box5674_1_gram5_right_eq : splitChild? row5674Orientation.signs box5674_1_gram5_run0 0 0 3 9 (-167754409182227) true = box5674_1_gram5_right := by decide +kernel

private def box5674_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram5_left.bind (run row5674Orientation.signs 3 0x403190634391))).map Grid.toRows)
private def box5674_1_gram6_run0 : Option (Grid 12) := box5674_1_gram6_run0Rows.map Grid.ofRows
private theorem box5674_1_gram6_run0_eq : (box5674_1_gram5_left.bind (run row5674Orientation.signs 3 0x403190634391)) = box5674_1_gram6_run0 := by decide +kernel

private theorem box5674_1_gram6_run : box5674_1_gram5_left.bind (run row5674Orientation.signs 3 0x403190634391) = box5674_1_gram6_run0 :=
  box5674_1_gram6_run0_eq

private def box5674_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram6_run0 0 0 7 9 (-180796002362037) false).map Grid.toRows)
private def box5674_1_gram6_left : Option (Grid 12) := box5674_1_gram6_leftRows.map Grid.ofRows
private theorem box5674_1_gram6_left_eq : splitChild? row5674Orientation.signs box5674_1_gram6_run0 0 0 7 9 (-180796002362037) false = box5674_1_gram6_left := by decide +kernel

private def box5674_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram6_run0 0 0 7 9 (-180796002362037) true).map Grid.toRows)
private def box5674_1_gram6_right : Option (Grid 12) := box5674_1_gram6_rightRows.map Grid.ofRows
private theorem box5674_1_gram6_right_eq : splitChild? row5674Orientation.signs box5674_1_gram6_run0 0 0 7 9 (-180796002362037) true = box5674_1_gram6_right := by decide +kernel

private def box5674_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram6_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_1_gram7_run0 : Option (Grid 12) := box5674_1_gram7_run0Rows.map Grid.ofRows
private theorem box5674_1_gram7_run0_eq : (box5674_1_gram6_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_1_gram7_run0 := by decide +kernel

private theorem box5674_1_gram7_run : box5674_1_gram6_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_1_gram7_run0 :=
  box5674_1_gram7_run0_eq

def box5674_1_gram7 : Tree 12 := .close 1 0x7394
private theorem box5674_1_gram7_checked : box5674_1_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram7_run (by decide +kernel)

private def box5674_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram6_right.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a2907274907290429072a9a397a29790727290))).map Grid.toRows)
private def box5674_1_gram8_run0 : Option (Grid 12) := box5674_1_gram8_run0Rows.map Grid.ofRows
private theorem box5674_1_gram8_run0_eq : (box5674_1_gram6_right.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a2907274907290429072a9a397a29790727290)) = box5674_1_gram8_run0 := by decide +kernel

private def box5674_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram8_run0.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a29072))).map Grid.toRows)
private def box5674_1_gram8_run8 : Option (Grid 12) := box5674_1_gram8_run8Rows.map Grid.ofRows
private theorem box5674_1_gram8_run8_eq : (box5674_1_gram8_run0.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a29072)) = box5674_1_gram8_run8 := by decide +kernel

private def box5674_1_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram8_run8.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a492907242919261))).map Grid.toRows)
private def box5674_1_gram8_run16 : Option (Grid 12) := box5674_1_gram8_run16Rows.map Grid.ofRows
private theorem box5674_1_gram8_run16_eq : (box5674_1_gram8_run8.bind (run row5674Orientation.signs 8 0x7432421043a972a93296a2954093927395a2a492907242919261)) = box5674_1_gram8_run16 := by decide +kernel

private def box5674_1_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram8_run16.bind (run row5674Orientation.signs 5 0x7432421043a972a93296))).map Grid.toRows)
private def box5674_1_gram8_run24 : Option (Grid 12) := box5674_1_gram8_run24Rows.map Grid.ofRows
private theorem box5674_1_gram8_run24_eq : (box5674_1_gram8_run16.bind (run row5674Orientation.signs 5 0x7432421043a972a93296)) = box5674_1_gram8_run24 := by decide +kernel

private theorem box5674_1_gram8_run : box5674_1_gram6_right.bind (run row5674Orientation.signs 29 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a2907274907290429072a9a397a29790727290) = box5674_1_gram8_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a2907274907290429072a9a397a29790727290 box5674_1_gram8_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a29072 box5674_1_gram8_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x7432421043a972a93296a2954093927395a2a492907242919261 box5674_1_gram8_run16_eq (box5674_1_gram8_run24_eq)))

def box5674_1_gram8 : Tree 12 := .close 29 0x7432421043a972a93296a2954093927395a2a49290724291926132612190427072a9a297a29595a2907274907290429072a9a397a29790727290
private theorem box5674_1_gram8_checked : box5674_1_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram8_run (by decide +kernel)

def box5674_1_gram6 : Tree 12 := .split 3 0x403190634391 7 9 (-180796002362037) box5674_1_gram7 box5674_1_gram8
private theorem box5674_1_gram6_checked : box5674_1_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram6_run box5674_1_gram6_left_eq box5674_1_gram6_right_eq box5674_1_gram7_checked box5674_1_gram8_checked

private def box5674_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram5_right.bind (run row5674Orientation.signs 8 0xa29572a995b8a295b93295b8b263b396b932b2639870b3969063b932))).map Grid.toRows)
private def box5674_1_gram9_run0 : Option (Grid 12) := box5674_1_gram9_run0Rows.map Grid.ofRows
private theorem box5674_1_gram9_run0_eq : (box5674_1_gram5_right.bind (run row5674Orientation.signs 8 0xa29572a995b8a295b93295b8b263b396b932b2639870b3969063b932)) = box5674_1_gram9_run0 := by decide +kernel

private def box5674_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram9_run0.bind (run row5674Orientation.signs 6 0xa29572a995b8a295b93295b8))).map Grid.toRows)
private def box5674_1_gram9_run8 : Option (Grid 12) := box5674_1_gram9_run8Rows.map Grid.ofRows
private theorem box5674_1_gram9_run8_eq : (box5674_1_gram9_run0.bind (run row5674Orientation.signs 6 0xa29572a995b8a295b93295b8)) = box5674_1_gram9_run8 := by decide +kernel

private theorem box5674_1_gram9_run : box5674_1_gram5_right.bind (run row5674Orientation.signs 14 0xa29572a995b8a295b93295b8b263b396b932b2639870b3969063b932) = box5674_1_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xa29572a995b8a295b93295b8b263b396b932b2639870b3969063b932 box5674_1_gram9_run0_eq (box5674_1_gram9_run8_eq)

private def box5674_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram9_run8 0 0 7 9 (-180796002362037) false).map Grid.toRows)
private def box5674_1_gram9_left : Option (Grid 12) := box5674_1_gram9_leftRows.map Grid.ofRows
private theorem box5674_1_gram9_left_eq : splitChild? row5674Orientation.signs box5674_1_gram9_run8 0 0 7 9 (-180796002362037) false = box5674_1_gram9_left := by decide +kernel

private def box5674_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram9_run8 0 0 7 9 (-180796002362037) true).map Grid.toRows)
private def box5674_1_gram9_right : Option (Grid 12) := box5674_1_gram9_rightRows.map Grid.ofRows
private theorem box5674_1_gram9_right_eq : splitChild? row5674Orientation.signs box5674_1_gram9_run8 0 0 7 9 (-180796002362037) true = box5674_1_gram9_right := by decide +kernel

private def box5674_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram9_left.bind (run row5674Orientation.signs 8 0x2173714343a972a97498a497a397719498747490))).map Grid.toRows)
private def box5674_1_gram10_run0 : Option (Grid 12) := box5674_1_gram10_run0Rows.map Grid.ofRows
private theorem box5674_1_gram10_run0_eq : (box5674_1_gram9_left.bind (run row5674Orientation.signs 8 0x2173714343a972a97498a497a397719498747490)) = box5674_1_gram10_run0 := by decide +kernel

private def box5674_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram10_run0.bind (run row5674Orientation.signs 2 0x21737143))).map Grid.toRows)
private def box5674_1_gram10_run8 : Option (Grid 12) := box5674_1_gram10_run8Rows.map Grid.ofRows
private theorem box5674_1_gram10_run8_eq : (box5674_1_gram10_run0.bind (run row5674Orientation.signs 2 0x21737143)) = box5674_1_gram10_run8 := by decide +kernel

private theorem box5674_1_gram10_run : box5674_1_gram9_left.bind (run row5674Orientation.signs 10 0x2173714343a972a97498a497a397719498747490) = box5674_1_gram10_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x2173714343a972a97498a497a397719498747490 box5674_1_gram10_run0_eq (box5674_1_gram10_run8_eq)

def box5674_1_gram10 : Tree 12 := .close 10 0x2173714343a972a97498a497a397719498747490
private theorem box5674_1_gram10_checked : box5674_1_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram10_run (by decide +kernel)

private def box5674_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram9_right.bind (run row5674Orientation.signs 8 0x91727132321072a9a29595a292612130a29732977293))).map Grid.toRows)
private def box5674_1_gram11_run0 : Option (Grid 12) := box5674_1_gram11_run0Rows.map Grid.ofRows
private theorem box5674_1_gram11_run0_eq : (box5674_1_gram9_right.bind (run row5674Orientation.signs 8 0x91727132321072a9a29595a292612130a29732977293)) = box5674_1_gram11_run0 := by decide +kernel

private def box5674_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram11_run0.bind (run row5674Orientation.signs 3 0x917271323210))).map Grid.toRows)
private def box5674_1_gram11_run8 : Option (Grid 12) := box5674_1_gram11_run8Rows.map Grid.ofRows
private theorem box5674_1_gram11_run8_eq : (box5674_1_gram11_run0.bind (run row5674Orientation.signs 3 0x917271323210)) = box5674_1_gram11_run8 := by decide +kernel

private theorem box5674_1_gram11_run : box5674_1_gram9_right.bind (run row5674Orientation.signs 11 0x91727132321072a9a29595a292612130a29732977293) = box5674_1_gram11_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x91727132321072a9a29595a292612130a29732977293 box5674_1_gram11_run0_eq (box5674_1_gram11_run8_eq)

def box5674_1_gram11 : Tree 12 := .close 11 0x91727132321072a9a29595a292612130a29732977293
private theorem box5674_1_gram11_checked : box5674_1_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram11_run (by decide +kernel)

def box5674_1_gram9 : Tree 12 := .split 14 0xa29572a995b8a295b93295b8b263b396b932b2639870b3969063b932 7 9 (-180796002362037) box5674_1_gram10 box5674_1_gram11
private theorem box5674_1_gram9_checked : box5674_1_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram9_run box5674_1_gram9_left_eq box5674_1_gram9_right_eq box5674_1_gram10_checked box5674_1_gram11_checked

def box5674_1_gram5 : Tree 12 := .split 7 0x80417231403172a9719443919261 3 9 (-167754409182227) box5674_1_gram6 box5674_1_gram9
private theorem box5674_1_gram5_checked : box5674_1_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram5_run box5674_1_gram5_left_eq box5674_1_gram5_right_eq box5674_1_gram6_checked box5674_1_gram9_checked

private def box5674_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram4_right.bind (run row5674Orientation.signs 4 0x8041409190639321))).map Grid.toRows)
private def box5674_1_gram12_run0 : Option (Grid 12) := box5674_1_gram12_run0Rows.map Grid.ofRows
private theorem box5674_1_gram12_run0_eq : (box5674_1_gram4_right.bind (run row5674Orientation.signs 4 0x8041409190639321)) = box5674_1_gram12_run0 := by decide +kernel

private theorem box5674_1_gram12_run : box5674_1_gram4_right.bind (run row5674Orientation.signs 4 0x8041409190639321) = box5674_1_gram12_run0 :=
  box5674_1_gram12_run0_eq

private def box5674_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram12_run0 0 0 3 9 (-159724147014516) false).map Grid.toRows)
private def box5674_1_gram12_left : Option (Grid 12) := box5674_1_gram12_leftRows.map Grid.ofRows
private theorem box5674_1_gram12_left_eq : splitChild? row5674Orientation.signs box5674_1_gram12_run0 0 0 3 9 (-159724147014516) false = box5674_1_gram12_left := by decide +kernel

private def box5674_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram12_run0 0 0 3 9 (-159724147014516) true).map Grid.toRows)
private def box5674_1_gram12_right : Option (Grid 12) := box5674_1_gram12_rightRows.map Grid.ofRows
private theorem box5674_1_gram12_right_eq : splitChild? row5674Orientation.signs box5674_1_gram12_run0 0 0 3 9 (-159724147014516) true = box5674_1_gram12_right := by decide +kernel

private def box5674_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram12_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_1_gram13_run0 : Option (Grid 12) := box5674_1_gram13_run0Rows.map Grid.ofRows
private theorem box5674_1_gram13_run0_eq : (box5674_1_gram12_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_1_gram13_run0 := by decide +kernel

private theorem box5674_1_gram13_run : box5674_1_gram12_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_1_gram13_run0 :=
  box5674_1_gram13_run0_eq

def box5674_1_gram13 : Tree 12 := .close 1 0x9031
private theorem box5674_1_gram13_checked : box5674_1_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram13_run (by decide +kernel)

private def box5674_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram12_right.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241749042909870a397b396b2939063b932))).map Grid.toRows)
private def box5674_1_gram14_run0 : Option (Grid 12) := box5674_1_gram14_run0Rows.map Grid.ofRows
private theorem box5674_1_gram14_run0_eq : (box5674_1_gram12_right.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241749042909870a397b396b2939063b932)) = box5674_1_gram14_run0 := by decide +kernel

private def box5674_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram14_run0.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241))).map Grid.toRows)
private def box5674_1_gram14_run8 : Option (Grid 12) := box5674_1_gram14_run8Rows.map Grid.ofRows
private theorem box5674_1_gram14_run8_eq : (box5674_1_gram14_run0.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241)) = box5674_1_gram14_run8 := by decide +kernel

private def box5674_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram14_run8.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b396))).map Grid.toRows)
private def box5674_1_gram14_run16 : Option (Grid 12) := box5674_1_gram14_run16Rows.map Grid.ofRows
private theorem box5674_1_gram14_run16_eq : (box5674_1_gram14_run8.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b396)) = box5674_1_gram14_run16 := by decide +kernel

private def box5674_1_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram14_run16.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870))).map Grid.toRows)
private def box5674_1_gram14_run24 : Option (Grid 12) := box5674_1_gram14_run24Rows.map Grid.ofRows
private theorem box5674_1_gram14_run24_eq : (box5674_1_gram14_run16.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b2a3819282919870)) = box5674_1_gram14_run24 := by decide +kernel

private def box5674_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram14_run24.bind (run row5674Orientation.signs 3 0x613232612130))).map Grid.toRows)
private def box5674_1_gram14_run32 : Option (Grid 12) := box5674_1_gram14_run32Rows.map Grid.ofRows
private theorem box5674_1_gram14_run32_eq : (box5674_1_gram14_run24.bind (run row5674Orientation.signs 3 0x613232612130)) = box5674_1_gram14_run32 := by decide +kernel

private theorem box5674_1_gram14_run : box5674_1_gram12_right.bind (run row5674Orientation.signs 35 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241749042909870a397b396b2939063b932) = box5674_1_gram14_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241749042909870a397b396b2939063b932 box5674_1_gram14_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241 box5674_1_gram14_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b396 box5674_1_gram14_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x6132326121306120321021b6b184b2a3819282919870 box5674_1_gram14_run24_eq (box5674_1_gram14_run32_eq))))

def box5674_1_gram14 : Tree 12 := .close 35 0x6132326121306120321021b6b184b2a3819282919870b470b7938192b062b93280417490b3968074a2b3b2a3ba93a293b93240918241749042909870a397b396b2939063b932
private theorem box5674_1_gram14_checked : box5674_1_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram14_run (by decide +kernel)

def box5674_1_gram12 : Tree 12 := .split 4 0x8041409190639321 3 9 (-159724147014516) box5674_1_gram13 box5674_1_gram14
private theorem box5674_1_gram12_checked : box5674_1_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram12_run box5674_1_gram12_left_eq box5674_1_gram12_right_eq box5674_1_gram13_checked box5674_1_gram14_checked

def box5674_1_gram4 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5674_1_gram5 box5674_1_gram12
private theorem box5674_1_gram4_checked : box5674_1_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram4_run box5674_1_gram4_left_eq box5674_1_gram4_right_eq box5674_1_gram5_checked box5674_1_gram12_checked

private theorem box5674_1_gram15_run : box5674_1_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram3_right

private def box5674_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram3_right 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5674_1_gram15_left : Option (Grid 12) := box5674_1_gram15_leftRows.map Grid.ofRows
private theorem box5674_1_gram15_left_eq : splitChild? row5674Orientation.signs box5674_1_gram3_right 0 0 1 9 (59612430392620) false = box5674_1_gram15_left := by decide +kernel

private def box5674_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram3_right 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5674_1_gram15_right : Option (Grid 12) := box5674_1_gram15_rightRows.map Grid.ofRows
private theorem box5674_1_gram15_right_eq : splitChild? row5674Orientation.signs box5674_1_gram3_right 0 0 1 9 (59612430392620) true = box5674_1_gram15_right := by decide +kernel

private def box5674_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram15_left.bind (run row5674Orientation.signs 2 0x72a99261))).map Grid.toRows)
private def box5674_1_gram16_run0 : Option (Grid 12) := box5674_1_gram16_run0Rows.map Grid.ofRows
private theorem box5674_1_gram16_run0_eq : (box5674_1_gram15_left.bind (run row5674Orientation.signs 2 0x72a99261)) = box5674_1_gram16_run0 := by decide +kernel

private theorem box5674_1_gram16_run : box5674_1_gram15_left.bind (run row5674Orientation.signs 2 0x72a99261) = box5674_1_gram16_run0 :=
  box5674_1_gram16_run0_eq

private def box5674_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram16_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5674_1_gram16_left : Option (Grid 12) := box5674_1_gram16_leftRows.map Grid.ofRows
private theorem box5674_1_gram16_left_eq : splitChild? row5674Orientation.signs box5674_1_gram16_run0 0 0 3 9 (-167754409182227) false = box5674_1_gram16_left := by decide +kernel

private def box5674_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram16_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5674_1_gram16_right : Option (Grid 12) := box5674_1_gram16_rightRows.map Grid.ofRows
private theorem box5674_1_gram16_right_eq : splitChild? row5674Orientation.signs box5674_1_gram16_run0 0 0 3 9 (-167754409182227) true = box5674_1_gram16_right := by decide +kernel

private def box5674_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram16_left.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291926191737163a063a697a39776939063))).map Grid.toRows)
private def box5674_1_gram17_run0 : Option (Grid 12) := box5674_1_gram17_run0Rows.map Grid.ofRows
private theorem box5674_1_gram17_run0_eq : (box5674_1_gram16_left.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291926191737163a063a697a39776939063)) = box5674_1_gram17_run0 := by decide +kernel

private def box5674_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram17_run0.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291))).map Grid.toRows)
private def box5674_1_gram17_run8 : Option (Grid 12) := box5674_1_gram17_run8Rows.map Grid.ofRows
private theorem box5674_1_gram17_run8_eq : (box5674_1_gram17_run0.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291)) = box5674_1_gram17_run8 := by decide +kernel

private def box5674_1_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram17_run8.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2))).map Grid.toRows)
private def box5674_1_gram17_run16 : Option (Grid 12) := box5674_1_gram17_run16Rows.map Grid.ofRows
private theorem box5674_1_gram17_run16_eq : (box5674_1_gram17_run8.bind (run row5674Orientation.signs 8 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2)) = box5674_1_gram17_run16 := by decide +kernel

private def box5674_1_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram17_run16.bind (run row5674Orientation.signs 7 0x907272a9a29595a2a29782767290))).map Grid.toRows)
private def box5674_1_gram17_run24 : Option (Grid 12) := box5674_1_gram17_run24Rows.map Grid.ofRows
private theorem box5674_1_gram17_run24_eq : (box5674_1_gram17_run16.bind (run row5674Orientation.signs 7 0x907272a9a29595a2a29782767290)) = box5674_1_gram17_run24 := by decide +kernel

private theorem box5674_1_gram17_run : box5674_1_gram16_left.bind (run row5674Orientation.signs 31 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291926191737163a063a697a39776939063) = box5674_1_gram17_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291926191737163a063a697a39776939063 box5674_1_gram17_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291 box5674_1_gram17_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2 box5674_1_gram17_run16_eq (box5674_1_gram17_run24_eq)))

private def box5674_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram17_run24 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5674_1_gram17_left : Option (Grid 12) := box5674_1_gram17_leftRows.map Grid.ofRows
private theorem box5674_1_gram17_left_eq : splitChild? row5674Orientation.signs box5674_1_gram17_run24 0 0 7 9 (-133334497181353) false = box5674_1_gram17_left := by decide +kernel

private def box5674_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram17_run24 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5674_1_gram17_right : Option (Grid 12) := box5674_1_gram17_rightRows.map Grid.ofRows
private theorem box5674_1_gram17_right_eq : splitChild? row5674Orientation.signs box5674_1_gram17_run24 0 0 7 9 (-133334497181353) true = box5674_1_gram17_right := by decide +kernel

private def box5674_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram17_left.bind (run row5674Orientation.signs 8 0x3210329721b6b184b2438192b432829142914270423043a972a9a3979173a4928192749042909870))).map Grid.toRows)
private def box5674_1_gram18_run0 : Option (Grid 12) := box5674_1_gram18_run0Rows.map Grid.ofRows
private theorem box5674_1_gram18_run0_eq : (box5674_1_gram17_left.bind (run row5674Orientation.signs 8 0x3210329721b6b184b2438192b432829142914270423043a972a9a3979173a4928192749042909870)) = box5674_1_gram18_run0 := by decide +kernel

private def box5674_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram18_run0.bind (run row5674Orientation.signs 8 0x3210329721b6b184b2438192b432829142914270423043a9))).map Grid.toRows)
private def box5674_1_gram18_run8 : Option (Grid 12) := box5674_1_gram18_run8Rows.map Grid.ofRows
private theorem box5674_1_gram18_run8_eq : (box5674_1_gram18_run0.bind (run row5674Orientation.signs 8 0x3210329721b6b184b2438192b432829142914270423043a9)) = box5674_1_gram18_run8 := by decide +kernel

private def box5674_1_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram18_run8.bind (run row5674Orientation.signs 4 0x3210329721b6b184))).map Grid.toRows)
private def box5674_1_gram18_run16 : Option (Grid 12) := box5674_1_gram18_run16Rows.map Grid.ofRows
private theorem box5674_1_gram18_run16_eq : (box5674_1_gram18_run8.bind (run row5674Orientation.signs 4 0x3210329721b6b184)) = box5674_1_gram18_run16 := by decide +kernel

private theorem box5674_1_gram18_run : box5674_1_gram17_left.bind (run row5674Orientation.signs 20 0x3210329721b6b184b2438192b432829142914270423043a972a9a3979173a4928192749042909870) = box5674_1_gram18_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x3210329721b6b184b2438192b432829142914270423043a972a9a3979173a4928192749042909870 box5674_1_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x3210329721b6b184b2438192b432829142914270423043a9 box5674_1_gram18_run8_eq (box5674_1_gram18_run16_eq))

def box5674_1_gram18 : Tree 12 := .close 20 0x3210329721b6b184b2438192b432829142914270423043a972a9a3979173a4928192749042909870
private theorem box5674_1_gram18_checked : box5674_1_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram18_run (by decide +kernel)

private def box5674_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram17_right.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a2919261a1902190a120a0979073a0929072))).map Grid.toRows)
private def box5674_1_gram19_run0 : Option (Grid 12) := box5674_1_gram19_run0Rows.map Grid.ofRows
private theorem box5674_1_gram19_run0_eq : (box5674_1_gram17_right.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a2919261a1902190a120a0979073a0929072)) = box5674_1_gram19_run0 := by decide +kernel

private def box5674_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram19_run0.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a291))).map Grid.toRows)
private def box5674_1_gram19_run8 : Option (Grid 12) := box5674_1_gram19_run8Rows.map Grid.ofRows
private theorem box5674_1_gram19_run8_eq : (box5674_1_gram19_run0.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a291)) = box5674_1_gram19_run8 := by decide +kernel

private def box5674_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram19_run8.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a0976097))).map Grid.toRows)
private def box5674_1_gram19_run16 : Option (Grid 12) := box5674_1_gram19_run16Rows.map Grid.ofRows
private theorem box5674_1_gram19_run16_eq : (box5674_1_gram19_run8.bind (run row5674Orientation.signs 8 0x95a09570756097209520652072a9a0976097)) = box5674_1_gram19_run16 := by decide +kernel

private def box5674_1_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram19_run16.bind (run row5674Orientation.signs 1 0x95a0))).map Grid.toRows)
private def box5674_1_gram19_run24 : Option (Grid 12) := box5674_1_gram19_run24Rows.map Grid.ofRows
private theorem box5674_1_gram19_run24_eq : (box5674_1_gram19_run16.bind (run row5674Orientation.signs 1 0x95a0)) = box5674_1_gram19_run24 := by decide +kernel

private theorem box5674_1_gram19_run : box5674_1_gram17_right.bind (run row5674Orientation.signs 25 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a2919261a1902190a120a0979073a0929072) = box5674_1_gram19_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a2919261a1902190a120a0979073a0929072 box5674_1_gram19_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a291 box5674_1_gram19_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x95a09570756097209520652072a9a0976097 box5674_1_gram19_run16_eq (box5674_1_gram19_run24_eq)))

def box5674_1_gram19 : Tree 12 := .close 25 0x95a09570756097209520652072a9a09760975097a295907395a250a2a0927092a2919261a1902190a120a0979073a0929072
private theorem box5674_1_gram19_checked : box5674_1_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram19_run (by decide +kernel)

def box5674_1_gram17 : Tree 12 := .split 31 0x907272a9a29595a2a29782767290907272a9a29595a2a29772a9a29595a2a29780414031729072a9804343914291926191737163a063a697a39776939063 7 9 (-133334497181353) box5674_1_gram18 box5674_1_gram19
private theorem box5674_1_gram17_checked : box5674_1_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram17_run box5674_1_gram17_left_eq box5674_1_gram17_right_eq box5674_1_gram18_checked box5674_1_gram19_checked

private def box5674_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram16_right.bind (run row5674Orientation.signs 8 0xb263a063a697a397b396769372939063b932))).map Grid.toRows)
private def box5674_1_gram20_run0 : Option (Grid 12) := box5674_1_gram20_run0Rows.map Grid.ofRows
private theorem box5674_1_gram20_run0_eq : (box5674_1_gram16_right.bind (run row5674Orientation.signs 8 0xb263a063a697a397b396769372939063b932)) = box5674_1_gram20_run0 := by decide +kernel

private def box5674_1_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram20_run0.bind (run row5674Orientation.signs 1 0xb263))).map Grid.toRows)
private def box5674_1_gram20_run8 : Option (Grid 12) := box5674_1_gram20_run8Rows.map Grid.ofRows
private theorem box5674_1_gram20_run8_eq : (box5674_1_gram20_run0.bind (run row5674Orientation.signs 1 0xb263)) = box5674_1_gram20_run8 := by decide +kernel

private theorem box5674_1_gram20_run : box5674_1_gram16_right.bind (run row5674Orientation.signs 9 0xb263a063a697a397b396769372939063b932) = box5674_1_gram20_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb263a063a697a397b396769372939063b932 box5674_1_gram20_run0_eq (box5674_1_gram20_run8_eq)

private def box5674_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram20_run8 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5674_1_gram20_left : Option (Grid 12) := box5674_1_gram20_leftRows.map Grid.ofRows
private theorem box5674_1_gram20_left_eq : splitChild? row5674Orientation.signs box5674_1_gram20_run8 0 0 7 9 (-133334497181353) false = box5674_1_gram20_left := by decide +kernel

private def box5674_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram20_run8 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5674_1_gram20_right : Option (Grid 12) := box5674_1_gram20_rightRows.map Grid.ofRows
private theorem box5674_1_gram20_right_eq : splitChild? row5674Orientation.signs box5674_1_gram20_run8 0 0 7 9 (-133334497181353) true = box5674_1_gram20_right := by decide +kernel

private def box5674_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram20_left.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297a295b2a3ba9395a272a9a397a297a097))).map Grid.toRows)
private def box5674_1_gram21_run0 : Option (Grid 12) := box5674_1_gram21_run0Rows.map Grid.ofRows
private theorem box5674_1_gram21_run0_eq : (box5674_1_gram20_left.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297a295b2a3ba9395a272a9a397a297a097)) = box5674_1_gram21_run0 := by decide +kernel

private def box5674_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram21_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297))).map Grid.toRows)
private def box5674_1_gram21_run8 : Option (Grid 12) := box5674_1_gram21_run8Rows.map Grid.ofRows
private theorem box5674_1_gram21_run8_eq : (box5674_1_gram21_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297)) = box5674_1_gram21_run8 := by decide +kernel

private def box5674_1_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram21_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3))).map Grid.toRows)
private def box5674_1_gram21_run16 : Option (Grid 12) := box5674_1_gram21_run16Rows.map Grid.ofRows
private theorem box5674_1_gram21_run16_eq : (box5674_1_gram21_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3)) = box5674_1_gram21_run16 := by decide +kernel

private def box5674_1_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram21_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52))).map Grid.toRows)
private def box5674_1_gram21_run24 : Option (Grid 12) := box5674_1_gram21_run24Rows.map Grid.ofRows
private theorem box5674_1_gram21_run24_eq : (box5674_1_gram21_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52)) = box5674_1_gram21_run24 := by decide +kernel

private def box5674_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram21_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a297))).map Grid.toRows)
private def box5674_1_gram21_run32 : Option (Grid 12) := box5674_1_gram21_run32Rows.map Grid.ofRows
private theorem box5674_1_gram21_run32_eq : (box5674_1_gram21_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba529521213051a9a297)) = box5674_1_gram21_run32 := by decide +kernel

private theorem box5674_1_gram21_run : box5674_1_gram20_left.bind (run row5674Orientation.signs 40 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297a295b2a3ba9395a272a9a397a297a097) = box5674_1_gram21_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297a295b2a3ba9395a272a9a397a297a097 box5674_1_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297 box5674_1_gram21_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3 box5674_1_gram21_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52 box5674_1_gram21_run24_eq (box5674_1_gram21_run32_eq))))

def box5674_1_gram21 : Tree 12 := .close 40 0x92a5a2b3b2a3ba529521213051a9a2973297a295a1b351b3b2a395a2b162ba52a132952172a951a9a297b396a29551b3b2a395a2b162b932a132a12072a9a297a295b2a3ba9395a272a9a397a297a097
private theorem box5674_1_gram21_checked : box5674_1_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram21_run (by decide +kernel)

private def box5674_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram20_right.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a295a173716395a2a397a2977293))).map Grid.toRows)
private def box5674_1_gram22_run0 : Option (Grid 12) := box5674_1_gram22_run0Rows.map Grid.ofRows
private theorem box5674_1_gram22_run0_eq : (box5674_1_gram20_right.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a295a173716395a2a397a2977293)) = box5674_1_gram22_run0 := by decide +kernel

private def box5674_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram22_run0.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a297))).map Grid.toRows)
private def box5674_1_gram22_run8 : Option (Grid 12) := box5674_1_gram22_run8Rows.map Grid.ofRows
private theorem box5674_1_gram22_run8_eq : (box5674_1_gram22_run0.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a297)) = box5674_1_gram22_run8 := by decide +kernel

private def box5674_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram22_run8.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a2))).map Grid.toRows)
private def box5674_1_gram22_run16 : Option (Grid 12) := box5674_1_gram22_run16Rows.map Grid.ofRows
private theorem box5674_1_gram22_run16_eq : (box5674_1_gram22_run8.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a2)) = box5674_1_gram22_run16 := by decide +kernel

private def box5674_1_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram22_run16.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a57590))).map Grid.toRows)
private def box5674_1_gram22_run24 : Option (Grid 12) := box5674_1_gram22_run24Rows.map Grid.ofRows
private theorem box5674_1_gram22_run24_eq : (box5674_1_gram22_run16.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a57590)) = box5674_1_gram22_run24 := by decide +kernel

private def box5674_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram22_run24.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062))).map Grid.toRows)
private def box5674_1_gram22_run32 : Option (Grid 12) := box5674_1_gram22_run32Rows.map Grid.ofRows
private theorem box5674_1_gram22_run32_eq : (box5674_1_gram22_run24.bind (run row5674Orientation.signs 8 0x72a5a2957293a29175903210a17395a2719290725062)) = box5674_1_gram22_run32 := by decide +kernel

private def box5674_1_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram22_run32.bind (run row5674Orientation.signs 3 0x72a5a2957293))).map Grid.toRows)
private def box5674_1_gram22_run40 : Option (Grid 12) := box5674_1_gram22_run40Rows.map Grid.ofRows
private theorem box5674_1_gram22_run40_eq : (box5674_1_gram22_run32.bind (run row5674Orientation.signs 3 0x72a5a2957293)) = box5674_1_gram22_run40 := by decide +kernel

private theorem box5674_1_gram22_run : box5674_1_gram20_right.bind (run row5674Orientation.signs 43 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a295a173716395a2a397a2977293) = box5674_1_gram22_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a295a173716395a2a397a2977293 box5674_1_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a297 box5674_1_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a2 box5674_1_gram22_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a57590 box5674_1_gram22_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a2957293a29175903210a17395a2719290725062 box5674_1_gram22_run32_eq (box5674_1_gram22_run40_eq)))))

def box5674_1_gram22 : Tree 12 := .close 43 0x72a5a2957293a29175903210a17395a2719290725062a132603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a295a173716395a2a397a2977293
private theorem box5674_1_gram22_checked : box5674_1_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram22_run (by decide +kernel)

def box5674_1_gram20 : Tree 12 := .split 9 0xb263a063a697a397b396769372939063b932 7 9 (-133334497181353) box5674_1_gram21 box5674_1_gram22
private theorem box5674_1_gram20_checked : box5674_1_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram20_run box5674_1_gram20_left_eq box5674_1_gram20_right_eq box5674_1_gram21_checked box5674_1_gram22_checked

def box5674_1_gram16 : Tree 12 := .split 2 0x72a99261 3 9 (-167754409182227) box5674_1_gram17 box5674_1_gram20
private theorem box5674_1_gram16_checked : box5674_1_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram16_run box5674_1_gram16_left_eq box5674_1_gram16_right_eq box5674_1_gram17_checked box5674_1_gram20_checked

private def box5674_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram15_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_1_gram23_run0 : Option (Grid 12) := box5674_1_gram23_run0Rows.map Grid.ofRows
private theorem box5674_1_gram23_run0_eq : (box5674_1_gram15_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_1_gram23_run0 := by decide +kernel

private theorem box5674_1_gram23_run : box5674_1_gram15_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_1_gram23_run0 :=
  box5674_1_gram23_run0_eq

private def box5674_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram23_run0 0 0 3 9 (-159724147014516) false).map Grid.toRows)
private def box5674_1_gram23_left : Option (Grid 12) := box5674_1_gram23_leftRows.map Grid.ofRows
private theorem box5674_1_gram23_left_eq : splitChild? row5674Orientation.signs box5674_1_gram23_run0 0 0 3 9 (-159724147014516) false = box5674_1_gram23_left := by decide +kernel

private def box5674_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram23_run0 0 0 3 9 (-159724147014516) true).map Grid.toRows)
private def box5674_1_gram23_right : Option (Grid 12) := box5674_1_gram23_rightRows.map Grid.ofRows
private theorem box5674_1_gram23_right_eq : splitChild? row5674Orientation.signs box5674_1_gram23_run0 0 0 3 9 (-159724147014516) true = box5674_1_gram23_right := by decide +kernel

private def box5674_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram23_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_1_gram24_run0 : Option (Grid 12) := box5674_1_gram24_run0Rows.map Grid.ofRows
private theorem box5674_1_gram24_run0_eq : (box5674_1_gram23_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_1_gram24_run0 := by decide +kernel

private theorem box5674_1_gram24_run : box5674_1_gram23_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_1_gram24_run0 :=
  box5674_1_gram24_run0_eq

def box5674_1_gram24 : Tree 12 := .close 1 0x9031
private theorem box5674_1_gram24_checked : box5674_1_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram24_run (by decide +kernel)

private def box5674_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram23_right.bind (run row5674Orientation.signs 8 0xb396b9328041b2634091b39672939063b932))).map Grid.toRows)
private def box5674_1_gram25_run0 : Option (Grid 12) := box5674_1_gram25_run0Rows.map Grid.ofRows
private theorem box5674_1_gram25_run0_eq : (box5674_1_gram23_right.bind (run row5674Orientation.signs 8 0xb396b9328041b2634091b39672939063b932)) = box5674_1_gram25_run0 := by decide +kernel

private def box5674_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram25_run0.bind (run row5674Orientation.signs 1 0xb396))).map Grid.toRows)
private def box5674_1_gram25_run8 : Option (Grid 12) := box5674_1_gram25_run8Rows.map Grid.ofRows
private theorem box5674_1_gram25_run8_eq : (box5674_1_gram25_run0.bind (run row5674Orientation.signs 1 0xb396)) = box5674_1_gram25_run8 := by decide +kernel

private theorem box5674_1_gram25_run : box5674_1_gram23_right.bind (run row5674Orientation.signs 9 0xb396b9328041b2634091b39672939063b932) = box5674_1_gram25_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb396b9328041b2634091b39672939063b932 box5674_1_gram25_run0_eq (box5674_1_gram25_run8_eq)

private def box5674_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram25_run8 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5674_1_gram25_left : Option (Grid 12) := box5674_1_gram25_leftRows.map Grid.ofRows
private theorem box5674_1_gram25_left_eq : splitChild? row5674Orientation.signs box5674_1_gram25_run8 0 0 7 9 (-133334497181353) false = box5674_1_gram25_left := by decide +kernel

private def box5674_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram25_run8 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5674_1_gram25_right : Option (Grid 12) := box5674_1_gram25_rightRows.map Grid.ofRows
private theorem box5674_1_gram25_right_eq : splitChild? row5674Orientation.signs box5674_1_gram25_run8 0 0 7 9 (-133334497181353) true = box5674_1_gram25_right := by decide +kernel

private def box5674_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram25_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a995b8a397827676939870))).map Grid.toRows)
private def box5674_1_gram26_run0 : Option (Grid 12) := box5674_1_gram26_run0Rows.map Grid.ofRows
private theorem box5674_1_gram26_run0_eq : (box5674_1_gram25_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a995b8a397827676939870)) = box5674_1_gram26_run0 := by decide +kernel

private def box5674_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram26_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3))).map Grid.toRows)
private def box5674_1_gram26_run8 : Option (Grid 12) := box5674_1_gram26_run8Rows.map Grid.ofRows
private theorem box5674_1_gram26_run8_eq : (box5674_1_gram26_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3)) = box5674_1_gram26_run8 := by decide +kernel

private def box5674_1_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram26_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3))).map Grid.toRows)
private def box5674_1_gram26_run16 : Option (Grid 12) := box5674_1_gram26_run16Rows.map Grid.ofRows
private theorem box5674_1_gram26_run16_eq : (box5674_1_gram26_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3)) = box5674_1_gram26_run16 := by decide +kernel

private def box5674_1_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram26_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3))).map Grid.toRows)
private def box5674_1_gram26_run24 : Option (Grid 12) := box5674_1_gram26_run24Rows.map Grid.ofRows
private theorem box5674_1_gram26_run24_eq : (box5674_1_gram26_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3)) = box5674_1_gram26_run24 := by decide +kernel

private def box5674_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram26_run24.bind (run row5674Orientation.signs 7 0x21b6b2a5b184a2b3b2a38192ba32))).map Grid.toRows)
private def box5674_1_gram26_run32 : Option (Grid 12) := box5674_1_gram26_run32Rows.map Grid.ofRows
private theorem box5674_1_gram26_run32_eq : (box5674_1_gram26_run24.bind (run row5674Orientation.signs 7 0x21b6b2a5b184a2b3b2a38192ba32)) = box5674_1_gram26_run32 := by decide +kernel

private theorem box5674_1_gram26_run : box5674_1_gram25_left.bind (run row5674Orientation.signs 39 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a995b8a397827676939870) = box5674_1_gram26_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a995b8a397827676939870 box5674_1_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3 box5674_1_gram26_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3 box5674_1_gram26_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3 box5674_1_gram26_run24_eq (box5674_1_gram26_run32_eq))))

def box5674_1_gram26 : Tree 12 := .close 39 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab2a582a5a295a2b3b2a395a28192b062ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a995b8a397827676939870
private theorem box5674_1_gram26_checked : box5674_1_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram26_run (by decide +kernel)

private def box5674_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram25_right.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a19391737163a06395a2a397a29776937293))).map Grid.toRows)
private def box5674_1_gram27_run0 : Option (Grid 12) := box5674_1_gram27_run0Rows.map Grid.ofRows
private theorem box5674_1_gram27_run0_eq : (box5674_1_gram25_right.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a19391737163a06395a2a397a29776937293)) = box5674_1_gram27_run0 := by decide +kernel

private def box5674_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram27_run0.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a193))).map Grid.toRows)
private def box5674_1_gram27_run8 : Option (Grid 12) := box5674_1_gram27_run8Rows.map Grid.ofRows
private theorem box5674_1_gram27_run8_eq : (box5674_1_gram27_run0.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a193)) = box5674_1_gram27_run8 := by decide +kernel

private def box5674_1_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram27_run8.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b93243914091))).map Grid.toRows)
private def box5674_1_gram27_run16 : Option (Grid 12) := box5674_1_gram27_run16Rows.map Grid.ofRows
private theorem box5674_1_gram27_run16_eq : (box5674_1_gram27_run8.bind (run row5674Orientation.signs 8 0xa295a2b3a1b3b2a3ba9395a2b162b062b93243914091)) = box5674_1_gram27_run16 := by decide +kernel

private def box5674_1_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram27_run16.bind (run row5674Orientation.signs 3 0xa295a2b3a1b3))).map Grid.toRows)
private def box5674_1_gram27_run24 : Option (Grid 12) := box5674_1_gram27_run24Rows.map Grid.ofRows
private theorem box5674_1_gram27_run24_eq : (box5674_1_gram27_run16.bind (run row5674Orientation.signs 3 0xa295a2b3a1b3)) = box5674_1_gram27_run24 := by decide +kernel

private theorem box5674_1_gram27_run : box5674_1_gram25_right.bind (run row5674Orientation.signs 27 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a19391737163a06395a2a397a29776937293) = box5674_1_gram27_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a19391737163a06395a2a397a29776937293 box5674_1_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 11 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a193 box5674_1_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 3 0xa295a2b3a1b3b2a3ba9395a2b162b062b93243914091 box5674_1_gram27_run16_eq (box5674_1_gram27_run24_eq)))

private def box5674_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram27_run24 0 0 1 9 (75988110041394) false).map Grid.toRows)
private def box5674_1_gram27_left : Option (Grid 12) := box5674_1_gram27_leftRows.map Grid.ofRows
private theorem box5674_1_gram27_left_eq : splitChild? row5674Orientation.signs box5674_1_gram27_run24 0 0 1 9 (75988110041394) false = box5674_1_gram27_left := by decide +kernel

private def box5674_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram27_run24 0 0 1 9 (75988110041394) true).map Grid.toRows)
private def box5674_1_gram27_right : Option (Grid 12) := box5674_1_gram27_rightRows.map Grid.ofRows
private theorem box5674_1_gram27_right_eq : splitChild? row5674Orientation.signs box5674_1_gram27_run24 0 0 1 9 (75988110041394) true = box5674_1_gram27_right := by decide +kernel

private def box5674_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram27_left.bind (run row5674Orientation.signs 8 0x9372973292a7329772a5759095a2a2919031))).map Grid.toRows)
private def box5674_1_gram28_run0 : Option (Grid 12) := box5674_1_gram28_run0Rows.map Grid.ofRows
private theorem box5674_1_gram28_run0_eq : (box5674_1_gram27_left.bind (run row5674Orientation.signs 8 0x9372973292a7329772a5759095a2a2919031)) = box5674_1_gram28_run0 := by decide +kernel

private def box5674_1_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram28_run0.bind (run row5674Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5674_1_gram28_run8 : Option (Grid 12) := box5674_1_gram28_run8Rows.map Grid.ofRows
private theorem box5674_1_gram28_run8_eq : (box5674_1_gram28_run0.bind (run row5674Orientation.signs 1 0x9372)) = box5674_1_gram28_run8 := by decide +kernel

private theorem box5674_1_gram28_run : box5674_1_gram27_left.bind (run row5674Orientation.signs 9 0x9372973292a7329772a5759095a2a2919031) = box5674_1_gram28_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x9372973292a7329772a5759095a2a2919031 box5674_1_gram28_run0_eq (box5674_1_gram28_run8_eq)

def box5674_1_gram28 : Tree 12 := .close 9 0x9372973292a7329772a5759095a2a2919031
private theorem box5674_1_gram28_checked : box5674_1_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram28_run (by decide +kernel)

private def box5674_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram27_right.bind (run row5674Orientation.signs 8 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093b24395a2b1624391429140919031b430))).map Grid.toRows)
private def box5674_1_gram29_run0 : Option (Grid 12) := box5674_1_gram29_run0Rows.map Grid.ofRows
private theorem box5674_1_gram29_run0_eq : (box5674_1_gram27_right.bind (run row5674Orientation.signs 8 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093b24395a2b1624391429140919031b430)) = box5674_1_gram29_run0 := by decide +kernel

private def box5674_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram29_run0.bind (run row5674Orientation.signs 8 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093))).map Grid.toRows)
private def box5674_1_gram29_run8 : Option (Grid 12) := box5674_1_gram29_run8Rows.map Grid.ofRows
private theorem box5674_1_gram29_run8_eq : (box5674_1_gram29_run0.bind (run row5674Orientation.signs 8 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093)) = box5674_1_gram29_run8 := by decide +kernel

private def box5674_1_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram29_run8.bind (run row5674Orientation.signs 5 0x40b3b043b0a2a092b062))).map Grid.toRows)
private def box5674_1_gram29_run16 : Option (Grid 12) := box5674_1_gram29_run16Rows.map Grid.ofRows
private theorem box5674_1_gram29_run16_eq : (box5674_1_gram29_run8.bind (run row5674Orientation.signs 5 0x40b3b043b0a2a092b062)) = box5674_1_gram29_run16 := by decide +kernel

private theorem box5674_1_gram29_run : box5674_1_gram27_right.bind (run row5674Orientation.signs 21 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093b24395a2b1624391429140919031b430) = box5674_1_gram29_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093b24395a2b1624391429140919031b430 box5674_1_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093 box5674_1_gram29_run8_eq (box5674_1_gram29_run16_eq))

def box5674_1_gram29 : Tree 12 := .close 21 0x40b3b043b0a2a092b062ba52a2912190a097a295a1b3a1936093b24395a2b1624391429140919031b430
private theorem box5674_1_gram29_checked : box5674_1_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram29_run (by decide +kernel)

def box5674_1_gram27 : Tree 12 := .split 27 0xa295a2b3a1b3b2a3ba9395a2b162b062b9324391409190314290a295a2b3b2a3ba93a293a19391737163a06395a2a397a29776937293 1 9 (75988110041394) box5674_1_gram28 box5674_1_gram29
private theorem box5674_1_gram27_checked : box5674_1_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram27_run box5674_1_gram27_left_eq box5674_1_gram27_right_eq box5674_1_gram28_checked box5674_1_gram29_checked

def box5674_1_gram25 : Tree 12 := .split 9 0xb396b9328041b2634091b39672939063b932 7 9 (-133334497181353) box5674_1_gram26 box5674_1_gram27
private theorem box5674_1_gram25_checked : box5674_1_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram25_run box5674_1_gram25_left_eq box5674_1_gram25_right_eq box5674_1_gram26_checked box5674_1_gram27_checked

def box5674_1_gram23 : Tree 12 := .split 1 0x4391 3 9 (-159724147014516) box5674_1_gram24 box5674_1_gram25
private theorem box5674_1_gram23_checked : box5674_1_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram23_run box5674_1_gram23_left_eq box5674_1_gram23_right_eq box5674_1_gram24_checked box5674_1_gram25_checked

def box5674_1_gram15 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5674_1_gram16 box5674_1_gram23
private theorem box5674_1_gram15_checked : box5674_1_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram15_run box5674_1_gram15_left_eq box5674_1_gram15_right_eq box5674_1_gram16_checked box5674_1_gram23_checked

def box5674_1_gram3 : Tree 12 := .split 0 0x0 7 9 (-157065249771695) box5674_1_gram4 box5674_1_gram15
private theorem box5674_1_gram3_checked : box5674_1_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram3_run box5674_1_gram3_left_eq box5674_1_gram3_right_eq box5674_1_gram4_checked box5674_1_gram15_checked

private def box5674_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram2_right.bind (run row5674Orientation.signs 8 0xb9329321213053203210a295b2932130321095b65062b9329132603221303210932121303296b293))).map Grid.toRows)
private def box5674_1_gram30_run0 : Option (Grid 12) := box5674_1_gram30_run0Rows.map Grid.ofRows
private theorem box5674_1_gram30_run0_eq : (box5674_1_gram2_right.bind (run row5674Orientation.signs 8 0xb9329321213053203210a295b2932130321095b65062b9329132603221303210932121303296b293)) = box5674_1_gram30_run0 := by decide +kernel

private def box5674_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram30_run0.bind (run row5674Orientation.signs 8 0xb9329321213053203210a295b2932130321095b65062b932))).map Grid.toRows)
private def box5674_1_gram30_run8 : Option (Grid 12) := box5674_1_gram30_run8Rows.map Grid.ofRows
private theorem box5674_1_gram30_run8_eq : (box5674_1_gram30_run0.bind (run row5674Orientation.signs 8 0xb9329321213053203210a295b2932130321095b65062b932)) = box5674_1_gram30_run8 := by decide +kernel

private def box5674_1_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram30_run8.bind (run row5674Orientation.signs 4 0xb932932121305320))).map Grid.toRows)
private def box5674_1_gram30_run16 : Option (Grid 12) := box5674_1_gram30_run16Rows.map Grid.ofRows
private theorem box5674_1_gram30_run16_eq : (box5674_1_gram30_run8.bind (run row5674Orientation.signs 4 0xb932932121305320)) = box5674_1_gram30_run16 := by decide +kernel

private theorem box5674_1_gram30_run : box5674_1_gram2_right.bind (run row5674Orientation.signs 20 0xb9329321213053203210a295b2932130321095b65062b9329132603221303210932121303296b293) = box5674_1_gram30_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xb9329321213053203210a295b2932130321095b65062b9329132603221303210932121303296b293 box5674_1_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xb9329321213053203210a295b2932130321095b65062b932 box5674_1_gram30_run8_eq (box5674_1_gram30_run16_eq))

private def box5674_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram30_run16 0 0 7 9 (-157065249771695) false).map Grid.toRows)
private def box5674_1_gram30_left : Option (Grid 12) := box5674_1_gram30_leftRows.map Grid.ofRows
private theorem box5674_1_gram30_left_eq : splitChild? row5674Orientation.signs box5674_1_gram30_run16 0 0 7 9 (-157065249771695) false = box5674_1_gram30_left := by decide +kernel

private def box5674_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram30_run16 0 0 7 9 (-157065249771695) true).map Grid.toRows)
private def box5674_1_gram30_right : Option (Grid 12) := box5674_1_gram30_rightRows.map Grid.ofRows
private theorem box5674_1_gram30_right_eq : splitChild? row5674Orientation.signs box5674_1_gram30_run16 0 0 7 9 (-157065249771695) true = box5674_1_gram30_right := by decide +kernel

private def box5674_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram30_left.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693))).map Grid.toRows)
private def box5674_1_gram31_run0 : Option (Grid 12) := box5674_1_gram31_run0Rows.map Grid.ofRows
private theorem box5674_1_gram31_run0_eq : (box5674_1_gram30_left.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693)) = box5674_1_gram31_run0 := by decide +kernel

private def box5674_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram31_run0.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_1_gram31_run8 : Option (Grid 12) := box5674_1_gram31_run8Rows.map Grid.ofRows
private theorem box5674_1_gram31_run8_eq : (box5674_1_gram31_run0.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93)) = box5674_1_gram31_run8 := by decide +kernel

private def box5674_1_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram31_run8.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192))).map Grid.toRows)
private def box5674_1_gram31_run16 : Option (Grid 12) := box5674_1_gram31_run16Rows.map Grid.ofRows
private theorem box5674_1_gram31_run16_eq : (box5674_1_gram31_run8.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192)) = box5674_1_gram31_run16 := by decide +kernel

private def box5674_1_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram31_run16.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52))).map Grid.toRows)
private def box5674_1_gram31_run24 : Option (Grid 12) := box5674_1_gram31_run24Rows.map Grid.ofRows
private theorem box5674_1_gram31_run24_eq : (box5674_1_gram31_run16.bind (run row5674Orientation.signs 8 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52)) = box5674_1_gram31_run24 := by decide +kernel

private def box5674_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram31_run24.bind (run row5674Orientation.signs 6 0x97a3a3b2b26193a7b2a5a295))).map Grid.toRows)
private def box5674_1_gram31_run32 : Option (Grid 12) := box5674_1_gram31_run32Rows.map Grid.ofRows
private theorem box5674_1_gram31_run32_eq : (box5674_1_gram31_run24.bind (run row5674Orientation.signs 6 0x97a3a3b2b26193a7b2a5a295)) = box5674_1_gram31_run32 := by decide +kernel

private theorem box5674_1_gram31_run : box5674_1_gram30_left.bind (run row5674Orientation.signs 38 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693) = box5674_1_gram31_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693 box5674_1_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93 box5674_1_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192 box5674_1_gram31_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52 box5674_1_gram31_run24_eq (box5674_1_gram31_run32_eq))))

def box5674_1_gram31 : Tree 12 := .close 38 0x97a3a3b2b26193a7b2a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693
private theorem box5674_1_gram31_checked : box5674_1_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram31_run (by decide +kernel)

private def box5674_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram30_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_1_gram32_run0 : Option (Grid 12) := box5674_1_gram32_run0Rows.map Grid.ofRows
private theorem box5674_1_gram32_run0_eq : (box5674_1_gram30_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_1_gram32_run0 := by decide +kernel

private theorem box5674_1_gram32_run : box5674_1_gram30_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_1_gram32_run0 :=
  box5674_1_gram32_run0_eq

private def box5674_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram32_run0 0 0 1 9 (69972326874418) false).map Grid.toRows)
private def box5674_1_gram32_left : Option (Grid 12) := box5674_1_gram32_leftRows.map Grid.ofRows
private theorem box5674_1_gram32_left_eq : splitChild? row5674Orientation.signs box5674_1_gram32_run0 0 0 1 9 (69972326874418) false = box5674_1_gram32_left := by decide +kernel

private def box5674_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram32_run0 0 0 1 9 (69972326874418) true).map Grid.toRows)
private def box5674_1_gram32_right : Option (Grid 12) := box5674_1_gram32_rightRows.map Grid.ofRows
private theorem box5674_1_gram32_right_eq : splitChild? row5674Orientation.signs box5674_1_gram32_run0 0 0 1 9 (69972326874418) true = box5674_1_gram32_right := by decide +kernel

private def box5674_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram32_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b293b93232919321))).map Grid.toRows)
private def box5674_1_gram33_run0 : Option (Grid 12) := box5674_1_gram33_run0Rows.map Grid.ofRows
private theorem box5674_1_gram33_run0_eq : (box5674_1_gram32_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b293b93232919321)) = box5674_1_gram33_run0 := by decide +kernel

private def box5674_1_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram33_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b9329321))).map Grid.toRows)
private def box5674_1_gram33_run8 : Option (Grid 12) := box5674_1_gram33_run8Rows.map Grid.ofRows
private theorem box5674_1_gram33_run8_eq : (box5674_1_gram33_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b9329321)) = box5674_1_gram33_run8 := by decide +kernel

private def box5674_1_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram33_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396))).map Grid.toRows)
private def box5674_1_gram33_run16 : Option (Grid 12) := box5674_1_gram33_run16Rows.map Grid.ofRows
private theorem box5674_1_gram33_run16_eq : (box5674_1_gram33_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2ba32b396)) = box5674_1_gram33_run16 := by decide +kernel

private theorem box5674_1_gram33_run : box5674_1_gram32_left.bind (run row5674Orientation.signs 24 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b293b93232919321) = box5674_1_gram33_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b293b93232919321 box5674_1_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b9329321 box5674_1_gram33_run8_eq (box5674_1_gram33_run16_eq))

def box5674_1_gram33 : Tree 12 := .close 24 0x312032bab2a5a2b3b2a3a3b2ba32b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b293b93232919321
private theorem box5674_1_gram33_checked : box5674_1_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram33_run (by decide +kernel)

private theorem box5674_1_gram34_run : box5674_1_gram32_right.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram32_right :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram32_right

private def box5674_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram32_right 0 0 3 9 (-100890439905469) false).map Grid.toRows)
private def box5674_1_gram34_left : Option (Grid 12) := box5674_1_gram34_leftRows.map Grid.ofRows
private theorem box5674_1_gram34_left_eq : splitChild? row5674Orientation.signs box5674_1_gram32_right 0 0 3 9 (-100890439905469) false = box5674_1_gram34_left := by decide +kernel

private def box5674_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram32_right 0 0 3 9 (-100890439905469) true).map Grid.toRows)
private def box5674_1_gram34_right : Option (Grid 12) := box5674_1_gram34_rightRows.map Grid.ofRows
private theorem box5674_1_gram34_right_eq : splitChild? row5674Orientation.signs box5674_1_gram32_right 0 0 3 9 (-100890439905469) true = box5674_1_gram34_right := by decide +kernel

private def box5674_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram34_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b2a3ba9390634391))).map Grid.toRows)
private def box5674_1_gram35_run0 : Option (Grid 12) := box5674_1_gram35_run0Rows.map Grid.ofRows
private theorem box5674_1_gram35_run0_eq : (box5674_1_gram34_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b2a3ba9390634391)) = box5674_1_gram35_run0 := by decide +kernel

private def box5674_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram35_run0.bind (run row5674Orientation.signs 4 0x312021b6b194b430))).map Grid.toRows)
private def box5674_1_gram35_run8 : Option (Grid 12) := box5674_1_gram35_run8Rows.map Grid.ofRows
private theorem box5674_1_gram35_run8_eq : (box5674_1_gram35_run0.bind (run row5674Orientation.signs 4 0x312021b6b194b430)) = box5674_1_gram35_run8 := by decide +kernel

private theorem box5674_1_gram35_run : box5674_1_gram34_left.bind (run row5674Orientation.signs 12 0x312021b6b194b430b396b062b9324091b2a3ba9390634391) = box5674_1_gram35_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x312021b6b194b430b396b062b9324091b2a3ba9390634391 box5674_1_gram35_run0_eq (box5674_1_gram35_run8_eq)

def box5674_1_gram35 : Tree 12 := .close 12 0x312021b6b194b430b396b062b9324091b2a3ba9390634391
private theorem box5674_1_gram35_checked : box5674_1_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram35_run (by decide +kernel)

private def box5674_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram34_right.bind (run row5674Orientation.signs 8 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a39795b63296a295a2b3ba93b2939263b932))).map Grid.toRows)
private def box5674_1_gram36_run0 : Option (Grid 12) := box5674_1_gram36_run0Rows.map Grid.ofRows
private theorem box5674_1_gram36_run0_eq : (box5674_1_gram34_right.bind (run row5674Orientation.signs 8 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a39795b63296a295a2b3ba93b2939263b932)) = box5674_1_gram36_run0 := by decide +kernel

private def box5674_1_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram36_run0.bind (run row5674Orientation.signs 8 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a397))).map Grid.toRows)
private def box5674_1_gram36_run8 : Option (Grid 12) := box5674_1_gram36_run8Rows.map Grid.ofRows
private theorem box5674_1_gram36_run8_eq : (box5674_1_gram36_run0.bind (run row5674Orientation.signs 8 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a397)) = box5674_1_gram36_run8 := by decide +kernel

private def box5674_1_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram36_run8.bind (run row5674Orientation.signs 5 0xa295a2b395a3b2a39263))).map Grid.toRows)
private def box5674_1_gram36_run16 : Option (Grid 12) := box5674_1_gram36_run16Rows.map Grid.ofRows
private theorem box5674_1_gram36_run16_eq : (box5674_1_gram36_run8.bind (run row5674Orientation.signs 5 0xa295a2b395a3b2a39263)) = box5674_1_gram36_run16 := by decide +kernel

private theorem box5674_1_gram36_run : box5674_1_gram34_right.bind (run row5674Orientation.signs 21 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a39795b63296a295a2b3ba93b2939263b932) = box5674_1_gram36_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a39795b63296a295a2b3ba93b2939263b932 box5674_1_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a397 box5674_1_gram36_run8_eq (box5674_1_gram36_run16_eq))

def box5674_1_gram36 : Tree 12 := .close 21 0xa295a2b395a3b2a39263a3b253b2b3a2ba329321213053a9a39795b63296a295a2b3ba93b2939263b932
private theorem box5674_1_gram36_checked : box5674_1_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram36_run (by decide +kernel)

def box5674_1_gram34 : Tree 12 := .split 0 0x0 3 9 (-100890439905469) box5674_1_gram35 box5674_1_gram36
private theorem box5674_1_gram34_checked : box5674_1_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram34_run box5674_1_gram34_left_eq box5674_1_gram34_right_eq box5674_1_gram35_checked box5674_1_gram36_checked

def box5674_1_gram32 : Tree 12 := .split 1 0xa397 1 9 (69972326874418) box5674_1_gram33 box5674_1_gram34
private theorem box5674_1_gram32_checked : box5674_1_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram32_run box5674_1_gram32_left_eq box5674_1_gram32_right_eq box5674_1_gram33_checked box5674_1_gram34_checked

def box5674_1_gram30 : Tree 12 := .split 20 0xb9329321213053203210a295b2932130321095b65062b9329132603221303210932121303296b293 7 9 (-157065249771695) box5674_1_gram31 box5674_1_gram32
private theorem box5674_1_gram30_checked : box5674_1_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram30_run box5674_1_gram30_left_eq box5674_1_gram30_right_eq box5674_1_gram31_checked box5674_1_gram32_checked

def box5674_1_gram2 : Tree 12 := .split 0 0x0 3 9 (-130982063412074) box5674_1_gram3 box5674_1_gram30
theorem box5674_1_gram2_checked : box5674_1_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram2_run box5674_1_gram2_left_eq box5674_1_gram2_right_eq box5674_1_gram3_checked box5674_1_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
